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
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter constructs the set `AllCodes`{.Agda}, whose members are exactly the keys, at every arity, of formulas over the members of a given constructible set. Its membership theorems pass between a key, its arity numeral and the decoded formula. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章构造集合 `AllCodes`{.Agda}，其成员恰是给定可构造集合的成员为常元的公式在每个元数下的键。其成员关系定理在键、其元数数码与解码所得的公式之间往返。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は集合 `AllCodes`{.Agda} を構成する。その要素は、与えられた構成可能集合の要素を定数とする論理式の、すべてのアリティにおける鍵にちょうど一致する。その所属に関する定理は、鍵、そのアリティの数項、復号された論理式の間を行き来する。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.CodeSet {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( #_ )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr; module VCode )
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
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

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

```agda
hasWitnessAt : ∀ {n} → Fin n → Fin n → Formula S n
hasWitnessAt A x = ∃̇ ((var (suc x) ∈̇ var zero)
                      ∧̇ (closedAt zero ∧̇ shapedAt zero (suc A)))

hasWitness : S → Formula S 1
hasWitness A = ∃̇ ((var zero ≐ con A) ∧̇ hasWitnessAt zero (suc zero))

isCodeAny : S → Formula S 1
isCodeAny A = arityNumAtL zero ∧̇ hasWitness A
```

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

```agda
  IsKeyOverAny : S → Ω♯ ℓ
  IsKeyOverAny x =
    ∥ (Σ[ n ∶ ℕ ] Σ[ ψ ∶ Formula ⟪ A .fst ⟫ n ] (x .fst ≡ (keyS ψ) .fst)) ∥♯ₚ[ ℓ ]
    , null∥∥♯ _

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
