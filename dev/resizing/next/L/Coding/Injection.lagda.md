```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coded injections
<!--zh-->
# 编码单射
<!--ja-->
# 符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.Injection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _≐_; _⇒̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; isSheafL )
open import L.Coding.Model {ℓ} Ωr
  using ( appAt; appAt-adequate; svAt; svAt-out; domAt; domAt-in )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( extract )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

## Injectivity in the object language

```agda
injAt : ∀ {n} → Fin n → Formula S n
injAt f = ∀̇ (∀̇ (∀̇ (
      appAt (suc (suc (suc f))) (suc zero) (suc (suc zero))
  ⇒̇ (appAt (suc (suc (suc f))) zero (suc (suc zero))
  ⇒̇ (var (suc zero) ≐ var zero)))))

module _ {n : ℕ} (f : Fin n) (γ : Vec S n) where
  private
    Holds₀ : S → S → Type (ℓ-suc ℓ)
    Holds₀ x y = pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst

    at₁ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨ appAt (suc (suc (suc f))) (suc zero) (suc (suc zero)))
        ≡ (pr (x .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₁ y x x' = appAt-adequate (suc (suc (suc f))) (suc zero) (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)

    at₂ : (y x x' : S)
        → ((x' ∷ x ∷ y ∷ γ) ⊨ appAt (suc (suc (suc f))) zero (suc (suc zero)))
        ≡ (pr (x' .fst) (y .fst) ∈ (lookup f γ) .fst)
    at₂ y x x' = appAt-adequate (suc (suc (suc f))) zero (suc (suc zero)) (x' ∷ x ∷ y ∷ γ)

  injAt-out : ⟨ γ ⊨ injAt f ⟩♯
            → (y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst
  injAt-out h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (sym (at₁ y x x')) p) (subst ⟨_⟩♯ (sym (at₂ y x x')) q)

  injAt-in : ((y x x' : S) → Holds₀ x y → Holds₀ x' y → x .fst ≡ x' .fst)
           → ⟨ γ ⊨ injAt f ⟩♯
  injAt-in h y x x' p q = h y x x'
    (subst ⟨_⟩♯ (at₁ y x x') p) (subst ⟨_⟩♯ (at₂ y x x') q)
```

## Extracting an injection into the model

```agda
module Extract (F D : S)
               (sv : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
               (dm : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯) where
  γ : Vec S 2
  γ = F ∷ D ∷ []

  Holds : S → S → Type (ℓ-suc ℓ)
  Holds x y = pr (x .fst) (y .fst) ∈ᵗ F .fst

  Fib : S → Type (ℓ-suc ℓ)
  Fib x = Σ[ y ∶ S ] Holds x y

  private
    unique : (x y y' : S) → Holds x y → Holds x y' → y ≡ y'
    unique x y y' p q = Σ≡Prop (λ z → (isL z) .snd) (svAt-out zero γ sv x y y' p q)

  isPropFib : (x : S) → isProp (Fib x)
  isPropFib x (y , p) (y' , q) =
    Σ≡Prop (λ w → (pr (x .fst) (w .fst) ∈ F .fst) .fst .snd) (unique x y y' p q)

  toVal : (x : S) → ∥ Fib x ∥♯[ ℓ ] → Fib x
  toVal x = extract isSheafL (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .fst)
    (λ y → (pr (x .fst) (y .fst) ∈ F .fst) .snd) (unique x)

  Dom : Type (ℓ-suc ℓ)
  Dom = Σ[ x ∶ S ] (x .fst ∈ᵗ D .fst)

  fib : (u : Dom) → Fib (u .fst)
  fib u = toVal (u .fst) (domAt-in zero (suc zero) γ dm (u .fst) (u .snd))

  toFun : Dom → S
  toFun u = (fib u) .fst

  toFun-graph : (u : Dom) → Holds (u .fst) (toFun u)
  toFun-graph u = (fib u) .snd

  module _ (ij : ⟨ γ ⊨ injAt zero ⟩♯) where
    toFun-inj : (u v : Dom) → (toFun u) .fst ≡ (toFun v) .fst
              → (u .fst) .fst ≡ (v .fst) .fst
    toFun-inj u v e = injAt-out zero γ ij (toFun v) (u .fst) (v .fst)
      (subst (λ w → pr ((u .fst) .fst) w ∈ᵗ F .fst) e (toFun-graph u))
      (toFun-graph v)
```

## Restricting to the small carriers

```agda
module Small (F D C : S)
             (sv : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
             (dm : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
             (ij : ⟨ (F ∷ D ∷ []) ⊨ injAt zero ⟩♯)
             (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ C .fst) where
  module E = Extract F D sv dm

  toS : ⟪ D .fst ⟫ → S
  toS m = ⟪ D .fst ⟫↪ m
        , isL-trans {x = D .fst} {y = ⟪ D .fst ⟫↪ m} (member (D .fst) m) (D .snd)

  at : ⟪ D .fst ⟫ → E.Dom
  at m = toS m , member (D .fst) m

  fib : (m : ⟪ D .fst ⟫) → Σ[ k ∶ ⟪ C .fst ⟫ ] (⟪ C .fst ⟫↪ k ≡ (E.toFun (at m)) .fst)
  fib m = ∈-asFiber (ran (toS m) (E.toFun (at m)) (E.toFun-graph (at m)))

  small : ⟪ D .fst ⟫ → ⟪ C .fst ⟫
  small m = (fib m) .fst

  small-inj : (m n : ⟪ D .fst ⟫) → small m ≡ small n → m ≡ n
  small-inj m n e = ↪-inj {v = D .fst} {m = m} {n = n}
    (E.toFun-inj ij (at m) (at n)
      (sym ((fib m) .snd) ∙ cong ⟪ C .fst ⟫↪ e ∙ (fib n) .snd))
```
