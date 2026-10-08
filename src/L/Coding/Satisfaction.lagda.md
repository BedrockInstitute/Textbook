```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Satisfaction by recursion on formulas
<!--zh-->
# 沿公式递归构造满足关系
<!--ja-->
# 論理式上の再帰による充足関係
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter defines, by recursion on a formula, the set `Sat`{.Agda} of environments over a constructible set that satisfy the formula, cutting it by separation from the set of all environments of the right length. It states the membership condition of `Sat`{.Agda} for each of the ten formula constructors, with the atoms and falsity handled directly and each compound formula determined by the sets of its immediate subformulas. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章沿公式递归地定义 `Sat`{.Agda}，即某个可构造集合上满足该公式的环境之集，它由分离公理从相应长度的全体环境之集中截出。本章对公式的十种构造子分别陈述 `Sat`{.Agda} 的成员条件：原子公式与假直接处理，复合公式则由其直接子公式的集合决定。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は論理式に関する再帰で、構成可能集合上でその論理式を充足する環境の集合 `Sat`{.Agda} を定義する。この集合は、適切な長さの全環境の集合から分出公理によって切り出される。論理式の十種の構成子のそれぞれについて `Sat`{.Agda} の所属条件を述べる。原子論理式と矛盾は直接扱い、複合論理式はその直接の部分式の集合によって定まる。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Satisfaction {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula
        ; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( #_ )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ωr using ( appAt; appAt-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( consAtL; numL )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  nn : ℕ → S
  nn k = # k , numL k
```

```agda
tmIs : ∀ {n m} → Term S n → Fin m → Fin m → Formula S m
tmIs (var i) v e =
  ∃̇ ((var zero ≐ con (nn (toℕ i))) ∧̇ appAt (suc e) zero (suc v))
tmIs (con c) v e = var v ≐ con c
```

```agda
tmIs-var-in : ∀ {n m} (i : Fin n) (γ : Vec S m) (v e : Fin m)
            → pr (# (toℕ i)) ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst
            → ⟨ γ ⊨ tmIs {n} (var i) v e ⟩♯
tmIs-var-in i γ v e h = ∣ nn (toℕ i)
  , ( refl
    , subst ⟨_⟩♯ (sym (appAt-adequate (suc e) zero (suc v) (nn (toℕ i) ∷ γ))) h ) ∣♯

tmIs-var-out : ∀ {n m} (i : Fin n) (γ : Vec S m) (v e : Fin m)
             → ⟨ γ ⊨ tmIs {n} (var i) v e ⟩♯
             → pr (# (toℕ i)) ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst
tmIs-var-out i γ v e = recΩ
  (pr (# (toℕ i)) ((lookup v γ) .fst) ∈ (lookup e γ) .fst)
  (λ { (x , (qx , m)) →
    subst (λ w → pr w ((lookup v γ) .fst) ∈ᵗ (lookup e γ) .fst) qx
      (subst ⟨_⟩♯ (appAt-adequate (suc e) zero (suc v) (x ∷ γ)) m) })
```

```agda
private
  opaque
    sep : (a : S) → Formula S 1 → S
    sep a φ = hasSeparationL a φ .fst .fst

    sep-mem : (a : S) (φ : Formula S 1) (x : S)
            → (x ∈ˢ sep a φ) ≡ ((x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))
    sep-mem a φ = hasSeparationL a φ .fst .snd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  cond : ∀ {n} → Formula S n → Formula S 1

  Sat : ∀ {n} → Formula S n → S
  Sat {n} φ = sep (envSet B n) (cond φ)

  Sat-mem : ∀ {n} (φ : Formula S n) (x : S)
          → (x ∈ˢ Sat φ) ≡ ((x ∈ˢ envSet B n) ∧̃ ((x ∷ []) ⊨ cond φ))
  Sat-mem {n} φ = sep-mem (envSet B n) (cond φ)

  cond (t ∈̇ u) =
    (∃̇ (∃̇ ( tmIs t (suc zero) (suc (suc zero))
          ∧̇ ( tmIs u zero (suc (suc zero))
          ∧̇ (var (suc zero) ∈̇ var zero) ))))

  cond (t ≐ u) =
    (∃̇ (∃̇ ( tmIs t (suc zero) (suc (suc zero))
          ∧̇ ( tmIs u zero (suc (suc zero))
          ∧̇ (var (suc zero) ≐ var zero) ))))

  cond (a ∧̇ b) =
    ((var zero ∈̇ con (Sat a)) ∧̇ (var zero ∈̇ con (Sat b)))

  cond (a ∨̇ b) =
    ((var zero ∈̇ con (Sat a)) ∨̇ (var zero ∈̇ con (Sat b)))

  cond (a ⇒̇ b) =
    ((var zero ∈̇ con (Sat a)) ⇒̇ (var zero ∈̇ con (Sat b)))

  cond ⊥̇ = ⊥̇

  cond (∃̇ a) =
    (∃̇∈ (con B) (∃̇ ( consAtL zero (suc zero) (suc (suc zero))
                  ∧̇ (var zero ∈̇ con (Sat a)) )))

  cond (∀̇ a) =
    (∀̇∈ (con B) (∀̇ ( consAtL zero (suc zero) (suc (suc zero))
                  ⇒̇ (var zero ∈̇ con (Sat a)) )))

  cond (∀̇∈ t a) =
    (∀̇ ( tmIs t zero (suc zero)
      ⇒̇ ∀̇∈ (con B) ( (var zero ∈̇ var (suc zero))
                   ⇒̇ ∀̇ ( consAtL zero (suc zero) (suc (suc (suc zero)))
                       ⇒̇ (var zero ∈̇ con (Sat a)) ) ) ))

  cond (∃̇∈ t a) =
    (∃̇ ( tmIs t zero (suc zero)
      ∧̇ ∃̇∈ (con B) ( (var zero ∈̇ var (suc zero))
                   ∧̇ ∃̇ ( consAtL zero (suc zero) (suc (suc (suc zero)))
                       ∧̇ (var zero ∈̇ con (Sat a)) ) ) ))
```

```agda
  CondAtom : ∀ {n} → Term S n → Term S n
           → (S → S → Type (ℓ-suc ℓ)) → S → Type (ℓ-suc ℓ)
  CondAtom t u R z = Σ[ v ∶ S ] (Σ[ w ∶ S ]
    (⟨ (w ∷ v ∷ z ∷ []) ⊨ tmIs t (suc zero) (suc (suc zero)) ⟩♯
     × (⟨ (w ∷ v ∷ z ∷ []) ⊨ tmIs u zero (suc (suc zero)) ⟩♯ × R v w)))

  cond∈-in : ∀ {n} (t u : Term S n) (z : S)
           → ∥ CondAtom t u (λ v w → v .fst ∈ᵗ w .fst) z ∥♯[ ℓ ]
           → ⟨ (z ∷ []) ⊨ cond (t ∈̇ u) ⟩♯
  cond∈-in t u z = map♯ (λ { (v , (w , r)) → v , ∣ w , r ∣♯ })

  cond∈-out : ∀ {n} (t u : Term S n) (z : S)
            → ⟨ (z ∷ []) ⊨ cond (t ∈̇ u) ⟩♯
            → ∥ CondAtom t u (λ v w → v .fst ∈ᵗ w .fst) z ∥♯[ ℓ ]
  cond∈-out t u z h = bind♯ h
    (λ { (v , hv) → map♯ (λ { (w , r) → v , (w , r) }) hv })

  cond≐-in : ∀ {n} (t u : Term S n) (z : S)
           → ∥ CondAtom t u (λ v w → v .fst ≡ w .fst) z ∥♯[ ℓ ]
           → ⟨ (z ∷ []) ⊨ cond (t ≐ u) ⟩♯
  cond≐-in t u z = map♯ (λ { (v , (w , r)) → v , ∣ w , r ∣♯ })

  cond≐-out : ∀ {n} (t u : Term S n) (z : S)
            → ⟨ (z ∷ []) ⊨ cond (t ≐ u) ⟩♯
            → ∥ CondAtom t u (λ v w → v .fst ≡ w .fst) z ∥♯[ ℓ ]
  cond≐-out t u z h = bind♯ h
    (λ { (v , hv) → map♯ (λ { (w , r) → v , (w , r) }) hv })

  CondQuant : ∀ {n} → Formula S (suc n) → S → Type (ℓ-suc ℓ)
  CondQuant a z = Σ[ x ∶ S ] (x .fst ∈ᵗ B .fst
    × (Σ[ e' ∶ S ] (⟨ (e' ∷ x ∷ z ∷ []) ⊨ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
                    × e' .fst ∈ᵗ (Sat a) .fst)))

  cond∃-in : ∀ {n} (a : Formula S (suc n)) (z : S)
           → ∥ CondQuant a z ∥♯[ ℓ ] → ⟨ (z ∷ []) ⊨ cond (∃̇ a) ⟩♯
  cond∃-in a z = map♯ (λ { (x , (x∈ , (e' , r))) → x , (x∈ , ∣ e' , r ∣♯) })

  cond∃-out : ∀ {n} (a : Formula S (suc n)) (z : S)
            → ⟨ (z ∷ []) ⊨ cond (∃̇ a) ⟩♯ → ∥ CondQuant a z ∥♯[ ℓ ]
  cond∃-out a z h = bind♯ h
    (λ { (x , (x∈ , hv)) → map♯ (λ { (e' , r) → x , (x∈ , (e' , r)) }) hv })

  cond∀-in : ∀ {n} (a : Formula S (suc n)) (z : S)
           → ((x e' : S) → x .fst ∈ᵗ B .fst
              → ⟨ (e' ∷ x ∷ z ∷ []) ⊨ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
              → e' .fst ∈ᵗ (Sat a) .fst)
           → ⟨ (z ∷ []) ⊨ cond (∀̇ a) ⟩♯
  cond∀-in a z k x x∈ e' hc = k x e' x∈ hc

  cond∀-out : ∀ {n} (a : Formula S (suc n)) (z : S)
            → ⟨ (z ∷ []) ⊨ cond (∀̇ a) ⟩♯
            → ((x e' : S) → x .fst ∈ᵗ B .fst
               → ⟨ (e' ∷ x ∷ z ∷ []) ⊨ consAtL zero (suc zero) (suc (suc zero)) ⟩♯
               → e' .fst ∈ᵗ (Sat a) .fst)
  cond∀-out a z h x e' x∈ hc = h x x∈ e' hc

  CondBnd : ∀ {n} → Formula S (suc n) → S → S → Type (ℓ-suc ℓ)
  CondBnd a z w = Σ[ x ∶ S ] ((x .fst ∈ᵗ B .fst × x .fst ∈ᵗ w .fst)
    × (Σ[ e' ∶ S ]
        (⟨ (e' ∷ x ∷ w ∷ z ∷ []) ⊨ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
         × e' .fst ∈ᵗ (Sat a) .fst)))

  cond∃∈-in : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
            → ∥ (Σ[ w ∶ S ] (⟨ (w ∷ z ∷ []) ⊨ tmIs t zero (suc zero) ⟩♯
                             × ∥ CondBnd a z w ∥♯[ ℓ ])) ∥♯[ ℓ ]
            → ⟨ (z ∷ []) ⊨ cond (∃̇∈ t a) ⟩♯
  cond∃∈-in t a z = map♯
    (λ { (w , (hw , hx)) → w , (hw , map♯
      (λ { (x , ((x∈B , x∈w) , (e' , r))) → x , (x∈B , (x∈w , ∣ e' , r ∣♯)) })
      hx) })

  cond∃∈-out : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
             → ⟨ (z ∷ []) ⊨ cond (∃̇∈ t a) ⟩♯
             → ∥ (Σ[ w ∶ S ] (⟨ (w ∷ z ∷ []) ⊨ tmIs t zero (suc zero) ⟩♯
                              × ∥ CondBnd a z w ∥♯[ ℓ ])) ∥♯[ ℓ ]
  cond∃∈-out t a z h = bind♯ h
    (λ { (w , (hw , hx)) → ∣ w , (hw , bind♯ hx
      (λ { (x , (x∈B , (x∈w , hv))) → map♯
        (λ { (e' , r) → x , ((x∈B , x∈w) , (e' , r)) }) hv })) ∣♯ })

  cond∀∈-in : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
            → ((w : S) → ⟨ (w ∷ z ∷ []) ⊨ tmIs t zero (suc zero) ⟩♯
               → (x e' : S) → x .fst ∈ᵗ B .fst → x .fst ∈ᵗ w .fst
               → ⟨ (e' ∷ x ∷ w ∷ z ∷ [])
                    ⊨ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
               → e' .fst ∈ᵗ (Sat a) .fst)
            → ⟨ (z ∷ []) ⊨ cond (∀̇∈ t a) ⟩♯
  cond∀∈-in t a z k w hw x x∈B x∈w e' hc = k w hw x e' x∈B x∈w hc

  cond∀∈-out : ∀ {n} (t : Term S n) (a : Formula S (suc n)) (z : S)
             → ⟨ (z ∷ []) ⊨ cond (∀̇∈ t a) ⟩♯
             → ((w : S) → ⟨ (w ∷ z ∷ []) ⊨ tmIs t zero (suc zero) ⟩♯
                → (x e' : S) → x .fst ∈ᵗ B .fst → x .fst ∈ᵗ w .fst
                → ⟨ (e' ∷ x ∷ w ∷ z ∷ [])
                     ⊨ consAtL zero (suc zero) (suc (suc (suc zero))) ⟩♯
                → e' .fst ∈ᵗ (Sat a) .fst)
  cond∀∈-out t a z h w hw x e' x∈B x∈w hc = h w hw x x∈B x∈w e' hc
```
</div>
</details>
