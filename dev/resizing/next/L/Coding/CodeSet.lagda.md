```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The set of all formula codes
<!--zh-->
# 全体公式码之集
<!--ja-->
# すべての論理式の符号からなる集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.CodeSet {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯; bind♯
        ; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import V.Coding {ℓ} Ωr using ( pr; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Recursion {ℓ} Ωr using ( smallDom )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ; ω-specL )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( tagAtL; tagAtL-adequate )
open import L.Coding.Closure {ℓ} Ωr using ( closedAt )
open import L.Coding.CodeConstructibility {ℓ} Ωr using ( key; keyL; codeL; key∈closure )
open import L.Coding.SubformulaClosure {ℓ} Ωr using ( clo; closureClosed )
open import L.Coding.CodeShape {ℓ} Ωr using ( shapedAt; closureShaped )
open import L.Coding.FormulaRecovery {ℓ} Ωr using ( keyOf-fst; module Decode )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

private
  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t
```

## Is a key at a stated arity

```agda
keyArityAtL : ∀ {n} → Fin n → ℕ → Formula S n
keyArityAtL c k = ∃̇ (tagAtL (suc c) k zero)

keyArityAtL-out : ∀ {n} (c : Fin n) (k : ℕ) (γ : Vec S n)
                → ⟨ γ ⊨ keyArityAtL c k ⟩♯
                → ∥ (Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# k) (z .fst))) ∥♯[ ℓ ]
keyArityAtL-out c k γ = map♯
  (λ { (z , hz) →
    z , subst ⟨_⟩♯ (tagAtL-adequate (suc c) k zero (z ∷ γ)) hz })

keyArityAtL-in : ∀ {n} (c : Fin n) (k : ℕ) (γ : Vec S n) (z : S)
               → (lookup c γ) .fst ≡ pr (# k) (z .fst)
               → ⟨ γ ⊨ keyArityAtL c k ⟩♯
keyArityAtL-in c k γ z e =
  ∣ z , subst ⟨_⟩♯ (sym (tagAtL-adequate (suc c) k zero (z ∷ γ))) e ∣♯
```

## Is a key at some arity

```agda
arityNumAtL : ∀ {n} → Fin n → Formula S n
arityNumAtL c = ∃̇ (∃̇ (prAtL (suc (suc c)) (suc zero) zero
                     ∧̇ (var (suc zero) ∈̇ con ωʟ)))

arityNumAtL-out : ∀ {n} (c : Fin n) (γ : Vec S n)
                → ⟨ γ ⊨ arityNumAtL c ⟩♯
                → ∥ (Σ[ m ∶ ℕ ] Σ[ z ∶ S ]
                      ((lookup c γ) .fst ≡ pr (# m) (z .fst))) ∥♯[ ℓ ]
arityNumAtL-out c γ h = bind♯ h (λ w₁ → bind♯ (w₁ .snd) (λ w₂ →
  go (w₁ .fst) (w₂ .fst) (w₂ .snd .fst) (w₂ .snd .snd)))
  where
  go : (ar z : S)
     → ⟨ (z ∷ ar ∷ γ) ⊨ prAtL (suc (suc c)) (suc zero) zero ⟩♯
     → ⟨ ar ∈ˢ ωʟ ⟩♯
     → ∥ (Σ[ m ∶ ℕ ] Σ[ z' ∶ S ]
           ((lookup c γ) .fst ≡ pr (# m) (z' .fst))) ∥♯[ ℓ ]
  go ar z hp hω = map♯
    (λ { (m , qm) → lower m , z
       , ( subst ⟨_⟩♯
             (prAtL-adequate (suc (suc c)) (suc zero) zero (z ∷ ar ∷ γ)) hp
         ∙ cong (λ w → pr w (z .fst)) (qm ∙ numeralL-fst (lower m)) ) })
    (subst ⟨_⟩♯ (ω-specL ar) hω)

arityNumAtL-in : ∀ {n} (c : Fin n) (γ : Vec S n) (m : ℕ) (z : S)
               → (lookup c γ) .fst ≡ pr (# m) (z .fst)
               → ⟨ γ ⊨ arityNumAtL c ⟩♯
arityNumAtL-in c γ m z e = ∣ numeralL m , ∣ z
  , ( subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc c)) (suc zero) zero
        (z ∷ numeralL m ∷ γ)))
        (e ∙ cong (λ w → pr w (z .fst)) (sym (numeralL-fst m)))
    , subst ⟨_⟩♯ (sym (ω-specL (numeralL m))) ∣ lift m , refl ∣♯ ) ∣♯ ∣♯
```

## The predicate

```agda
hasWitnessAt : ∀ {n} → Fin n → Fin n → Formula S n
hasWitnessAt A x = ∃̇ ((var (suc x) ∈̇ var zero)
                      ∧̇ (closedAt zero ∧̇ shapedAt zero (suc A)))

hasWitness : S → Formula S 1
hasWitness A = ∃̇ ((var zero ≐ con A) ∧̇ hasWitnessAt zero (suc zero))

isCodeAny : S → Formula S 1
isCodeAny A = arityNumAtL zero ∧̇ hasWitness A
```

## The superset, and the set

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    ι : ⟪ A .fst ⟫ → V♯
    ι = ⟪ A .fst ⟫↪

    ι∈ : (m : ⟪ A .fst ⟫) → ι m ∈ᵗ A .fst
    ι∈ m = member (A .fst) m

    ιL : (m : ⟪ A .fst ⟫) → ⟨ isL (ι m) ⟩
    ιL m = isL-trans {x = A .fst} {y = ι m} (ι∈ m) (A .snd)

  codeS : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
  codeS φ = VCode.⌜ mapFo ι φ ⌝ , codeL ι ιL φ

  keyS : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
  keyS φ = key ι ιL φ , keyL ι ιL φ

  private
    smallAny : Σ[ d ∶ S ] ((p : Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n)
                          → ⟨ keyS (p .snd) ∈ˢ d ⟩♯)
    smallAny = smallDom (Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n) (λ p → keyS (p .snd))

    sepAny : isContr
      (SetOf (λ x → (x ∈ˢ smallAny .fst) ∧̃ ((x ∷ []) ⊨ isCodeAny A)))
    sepAny = hasSeparationL (smallAny .fst) (isCodeAny A)
```

## The witness, in and out

```agda
  witnessAt-in : ∀ {n k} (b c : Fin n) (γ : Vec S n) (φ : Formula ⟪ A .fst ⟫ k)
               → (lookup b γ) .fst ≡ A .fst
               → (lookup c γ) .fst ≡ (keyS φ) .fst
               → ⟨ γ ⊨ hasWitnessAt b c ⟩♯
  witnessAt-in b c γ φ qb qc = ∣ clo ι ιL φ
    , ( subst (λ w → w ∈ᵗ (clo ι ιL φ) .fst) (sym qc) (key∈closure ι ιL φ)
      , ( closureClosed ι ιL φ γ
        , closureShaped ι ιL φ b γ
            (λ m → subst (λ w → ι m ∈ᵗ w) (sym qb) (ι∈ m)) ) ) ∣♯

  witnessAt-out : ∀ {n} (b c : Fin n) (γ : Vec S n)
                → (lookup b γ) .fst ≡ A .fst
                → ⟨ γ ⊨ hasWitnessAt b c ⟩♯
                → (k : ℕ) (z : S) → (lookup c γ) .fst ≡ pr (# k) (z .fst)
                → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ]
                      ((lookup c γ) .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
  witnessAt-out b c γ qb hw k z qz = bind♯ hw viaSlot
    where
    Target : Type (ℓ-suc ℓ)
    Target = ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ]
                 ((lookup c γ) .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]

    onto : (y : V♯) → y ∈ᵗ (lookup b γ) .fst
         → ∥ Σ[ m ∶ ⟪ A .fst ⟫ ] (ι m ≡ y) ∥♯[ ℓ ]
    onto y y∈ = ∣ ∈-asFiber (subst (λ w → y ∈ᵗ w) qb y∈) ∣♯

    viaSlot : Σ[ C ∶ S ] ⟨ (C ∷ γ) ⊨ ((var (suc c) ∈̇ var zero)
                ∧̇ (closedAt zero ∧̇ shapedAt zero (suc b))) ⟩♯
            → Target
    viaSlot (C , (x∈C , (hcl , hsh))) = map♯
      (λ { (ψ , qψ) → ψ , (qz ∙ cong (pr (# k)) (sym qψ)) })
      (Decode.recover ι zero (suc b) (C ∷ γ) onto hcl hsh k z
        (subst (λ w → w ∈ᵗ C .fst) (qz ∙ sym (keyOf-fst k z)) x∈C))

  private
    witness-in : ∀ {n} (φ : Formula ⟪ A .fst ⟫ n)
               → ⟨ (keyS φ ∷ []) ⊨ hasWitness A ⟩♯
    witness-in φ = ∣ A , ( refl
      , witnessAt-in zero (suc zero) (A ∷ keyS φ ∷ []) φ refl refl ) ∣♯

    witness-out : (x : S) → ⟨ (x ∷ []) ⊨ hasWitness A ⟩♯
                → (k : ℕ) (z : S) → x .fst ≡ pr (# k) (z .fst)
                → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ] (x .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
    witness-out x hw k z qz = bind♯ hw viaCarrier
      where
      viaCarrier : Σ[ B ∶ S ] ⟨ (B ∷ x ∷ [])
                     ⊨ ((var zero ≐ con A) ∧̇ hasWitnessAt zero (suc zero)) ⟩♯
                 → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ] (x .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
      viaCarrier (B , (qB , hB)) =
        witnessAt-out zero (suc zero) (B ∷ x ∷ []) qB hB k z qz
```

## The set at every arity

```agda
  IsKeyOverAny : S → Ω♯ ℓ
  IsKeyOverAny x =
    ∥ (Σ[ n ∶ ℕ ] Σ[ ψ ∶ Formula ⟪ A .fst ⟫ n ] (x .fst ≡ (keyS ψ) .fst)) ∥♯ₚ[ ℓ ]
    , isNull∥∥♯ _

  opaque
    AllCodes : S
    AllCodes = sepAny .fst .fst

    key∈AllCodes : ∀ {n} (φ : Formula ⟪ A .fst ⟫ n) → ⟨ keyS φ ∈ˢ AllCodes ⟩♯
    key∈AllCodes {n} φ = subst ⟨_⟩♯ (sym (sepAny .fst .snd (keyS φ)))
      ( smallAny .snd (n , φ)
      , ( arityNumAtL-in zero (keyS φ ∷ []) n (codeS φ) refl
        , witness-in φ ) )

    AllCodes-out : (x : S) → ⟨ x ∈ˢ AllCodes ⟩♯ → ⟨ IsKeyOverAny x ⟩♯
    AllCodes-out x x∈ = bind♯
      (arityNumAtL-out zero (x ∷ []) (sat .fst))
      (λ { (k , z , qz) → map♯ (λ { (ψ , q) → k , ψ , q })
        (witness-out x (sat .snd) k z qz) })
      where
      sat : ⟨ (x ∷ []) ⊨ isCodeAny A ⟩♯
      sat = subst ⟨_⟩♯ (sepAny .fst .snd x) x∈ .snd

  AllCodes-in : (x : S) → ⟨ IsKeyOverAny x ⟩♯ → ⟨ x ∈ˢ AllCodes ⟩♯
  AllCodes-in x = recΩ (x ∈ˢ AllCodes)
    (λ { (n , ψ , q) →
      subst (λ w → w ∈ᵗ AllCodes .fst) (sym q) (key∈AllCodes ψ) })
```
</div>
</details>
