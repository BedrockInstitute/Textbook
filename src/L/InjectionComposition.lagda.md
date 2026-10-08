```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Composition and inclusion of coded injections
<!--zh-->
# 编码单射的复合与包含
<!--ja-->
# 符号化された単射の合成と包含
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter shows that coded injections compose (`injl-trans`{.Agda}) and that an inclusion of sets is coded by the identity graph (`inclusion-coded`{.Agda}). It also shows that no injection exists from `ω`{.Agda} into the square of a finite ordinal (`no-inj-finite-ω`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明编码单射可以复合 (`injl-trans`{.Agda})，且集合的包含由恒等映射的图编码 (`inclusion-coded`{.Agda})。本章还证明不存在从 `ω`{.Agda} 到有限序数之平方的单射 (`no-inj-finite-ω`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、符号化された単射が合成できること (`injl-trans`{.Agda}) と、集合の包含が恒等写像のグラフで符号化されること (`inclusion-coded`{.Agda}) を示す。また `ω`{.Agda} から有限順序数の平方への単射が存在しないこと (`no-inj-finite-ω`{.Agda}) も示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.InjectionComposition {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV; #_; ω )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; pr-inj )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ω-ord; #∈ω )
import L.Ordinal.SquareLaw {ℓ} Ω♯⁺r as SQ
open import L.Recursion {ℓ} Ω♯⁺r using ( smallDom )
open import L.Axioms.Full {ℓ} Ω♯⁺r using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ω♯⁺r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-in; svAt-out
        ; domAt; domAt-in; domAt-out; domAt-intro )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appC; appC-adequate ) public
open import L.Coding.Injection {ℓ} Ω♯⁺r using ( injAt; injAt-out; injAt-in; module Small )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjCode; InjL )
open import L.DefinableInjection {ℓ} Ω♯⁺r using ( DefinableMap ) renaming ( module Inj to DefinableInj )
```

```agda
open SQ using ( module FiniteBase )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
open FiniteBase using ( ω-mem→numeral; fromFin; fromFin-inj; fromFin-onto; module AbstractChase )
```

```agda
open import Cubical.Foundations.Equiv using ( retEq )
open import Cubical.Foundations.Univalence using ( pathToEquiv )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module StageBound (I : Type ℓ) (g : I → S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    bnd : S
    bnd = smallDom I g .fst

    below : (i : I) → (g i) .fst ∈ᵗ bnd .fst
    below = smallDom I g .snd
```

</div>
</details>

```agda
ω-limit : (γ : V♯) → γ ∈ᵗ ω → sucV γ ∈ᵗ ω
ω-limit γ γ∈ω = rec♯ ((sucV γ ∈ ω) .fst) ((sucV γ ∈ ω) .snd) go (ω-mem→numeral γ γ∈ω)
  where
  go : Σ[ n ∶ ℕ ] (γ ≡ # n) → sucV γ ∈ᵗ ω
  go (n , p) = subst (λ w → sucV w ∈ᵗ ω) (sym p) (#∈ω (suc n))

numeral-into-ω : (m : ℕ) → ⟪ # m ⟫ → ⟪ ω ⟫
numeral-into-ω m i = ∈-asFiber (ω-ord .fst (member (# m) i) (#∈ω m)) .fst

numeral-into-ω-inj : (m : ℕ) (i₁ i₂ : ⟪ # m ⟫)
                   → numeral-into-ω m i₁ ≡ numeral-into-ω m i₂ → i₁ ≡ i₂
numeral-into-ω-inj m i₁ i₂ e = ↪-inj {v = # m}
  (sym (∈-asFiber (ω-ord .fst (member (# m) i₁) (#∈ω m)) .snd)
    ∙ cong (⟪ ω ⟫↪) e
    ∙ ∈-asFiber (ω-ord .fst (member (# m) i₂) (#∈ω m)) .snd)

no-inj-finite-ω : (n : ℕ) → (f : ⟪ ω ⟫ → ⟪ # n ⟫ × ⟪ # n ⟫)
                → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
no-inj-finite-ω n f finj =
  AbstractChase.NoInj.no-inj
    (λ n → ⟪ # n ⟫) fromFin fromFin-inj fromFin-onto
    (⟪ ω ⟫) numeral-into-ω numeral-into-ω-inj
    n f finj

finite-excl-ω : (β : V♯) → IsOrd β → β ∈ᵗ ω
              → (f : ⟪ ω ⟫ → ⟪ β ⟫ × ⟪ β ⟫)
              → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
finite-excl-ω β oβ β∈ω f finj =
  rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (go t)) (ω-mem→numeral β β∈ω) .lower
  where
  go : Σ[ n ∶ ℕ ] (β ≡ # n) → ⊥₀
  go (n , p) = no-inj-finite-ω n f' finj'
    where
    e : ⟪ β ⟫ × ⟪ β ⟫ ≃ ⟪ # n ⟫ × ⟪ # n ⟫
    e = pathToEquiv (cong (λ w → ⟪ w ⟫ × ⟪ w ⟫) p)
    f' : ⟪ ω ⟫ → ⟪ # n ⟫ × ⟪ # n ⟫
    f' x = equivFun e (f x)
    finj' : (x y : ⟪ ω ⟫) → f' x ≡ f' y → x ≡ y
    finj' x y e' = finj x y (sym (retEq e (f x)) ∙ cong (invEq e) e' ∙ retEq e (f y))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairBound (D C : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Ix : Type ℓ
  Ix = ⟪ D .fst ⟫ × ⟪ C .fst ⟫

  private
    toD : ⟪ D .fst ⟫ → S
    toD m = ⟪ D .fst ⟫↪ m , isL-trans {x = D .fst} {y = ⟪ D .fst ⟫↪ m} (member (D .fst) m) (D .snd)

    toC : ⟪ C .fst ⟫ → S
    toC k = ⟪ C .fst ⟫↪ k , isL-trans {x = C .fst} {y = ⟪ C .fst ⟫↪ k} (member (C .fst) k) (C .snd)

    pw : Ix → S
    pw (m , k) = prʟ (toD m) (toC k)

    module SB = StageBound Ix pw

  bnd : S
  bnd = SB.bnd

  below : (x z : S) → x .fst ∈ᵗ D .fst → z .fst ∈ᵗ C .fst → pr (x .fst) (z .fst) ∈ᵗ bnd .fst
  below x z mx mz = subst (_∈ᵗ bnd .fst) pa (SB.below i)
    where
    fD : Σ[ m ∶ ⟪ D .fst ⟫ ] (⟪ D .fst ⟫↪ m ≡ x .fst)
    fD = ∈-asFiber mx
    fC : Σ[ k ∶ ⟪ C .fst ⟫ ] (⟪ C .fst ⟫↪ k ≡ z .fst)
    fC = ∈-asFiber mz
    i : Ix
    i = fD .fst , fC .fst
    pa : (pw i) .fst ≡ pr (x .fst) (z .fst)
    pa = prʟ-fst (toD (fD .fst)) (toC (fC .fst)) ∙ cong₂ pr (fD .snd) (fC .snd)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Relation (D C : S) (φ : Formula S 3) (P : S → S → Ω♯⁺ ℓ)
                (read : (x y e : S) → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩♯ → ⟨ P x y ⟩♯)
                (fill : (x y e : S) → ⟨ P x y ⟩♯ → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    fo : Formula S 1
    fo = ∃̇ (∃̇ (prAtL (suc (suc zero)) (suc zero) zero ∧̇ φ))

    rel : S
    rel = hasSeparationL (PairBound.bnd D C) fo .fst .fst

    out : (e : S) → e .fst ∈ᵗ rel .fst
        → ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (x .fst) (y .fst)) × ⟨ P x y ⟩♯) ∥♯[ ℓ ]
    out e h = rec♯ ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (x .fst) (y .fst)) × ⟨ P x y ⟩♯) ∥♯ₚ[ ℓ ]
      (null∥∥♯ _)
      (λ tx → map♯ (λ ty → tx .fst , ty .fst
         , subst ⟨_⟩♯ (prAtL-adequate (suc (suc zero)) (suc zero) zero (ty .fst ∷ tx .fst ∷ e ∷ []))
                 (ty .snd .fst)
         , read (tx .fst) (ty .fst) e (ty .snd .snd)) (tx .snd))
      (subst ⟨_⟩♯ (hasSeparationL (PairBound.bnd D C) fo .fst .snd e) h .snd)

    into : (x y : S) → x .fst ∈ᵗ D .fst → y .fst ∈ᵗ C .fst → ⟨ P x y ⟩♯
         → pr (x .fst) (y .fst) ∈ᵗ rel .fst
    into x y mx my h = subst (_∈ᵗ rel .fst) (prʟ-fst x y)
      (subst ⟨_⟩♯ (sym (hasSeparationL (PairBound.bnd D C) fo .fst .snd (prʟ x y)))
        ( subst (_∈ᵗ (PairBound.bnd D C) .fst) (sym (prʟ-fst x y)) (PairBound.below D C x y mx my)
        , ∣ x , ∣ y
          , subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc zero)) (suc zero) zero (y ∷ x ∷ prʟ x y ∷ [])))
              (prʟ-fst x y)
          , fill x y (prʟ x y) h ∣♯ ∣♯ ))

  pair-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ rel .fst → ⟨ P x y ⟩♯
  pair-out x y h = rec♯ (P x y .fst) (P x y .snd)
    (λ t → subst2 (λ a b → ⟨ P a b ⟩♯)
        (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj (sym (prʟ-fst x y) ∙ t .snd .snd .fst) .fst)))
        (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj (sym (prʟ-fst x y) ∙ t .snd .snd .fst) .snd)))
        (t .snd .snd .snd))
    (out (prʟ x y) (subst (_∈ᵗ rel .fst) (sym (prʟ-fst x y)) h))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Comp (D E C F H : S)
            (svF : ⟨ (F ∷ D ∷ []) ⊨ svAt zero ⟩♯)
            (dmF : ⟨ (F ∷ D ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ijF : ⟨ (F ∷ D ∷ []) ⊨ injAt zero ⟩♯)
            (ranF : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ E .fst)
            (svH : ⟨ (H ∷ E ∷ []) ⊨ svAt zero ⟩♯)
            (dmH : ⟨ (H ∷ E ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ijH : ⟨ (H ∷ E ∷ []) ⊨ injAt zero ⟩♯)
            (ranH : (y z : S) → pr (y .fst) (z .fst) ∈ᵗ H .fst → z .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    γF : Vec S 2
    γF = F ∷ D ∷ []

    γH : Vec S 2
    γH = H ∷ E ∷ []

    Link : S → S → S → Type (ℓ-suc ℓ)
    Link x z y = (pr (x .fst) (y .fst) ∈ᵗ F .fst) × (pr (y .fst) (z .fst) ∈ᵗ H .fst)

    Chain : S → S → Ω♯⁺ ℓ
    Chain x z = ∥ Σ[ y ∶ S ] Link x z y ∥♯ₚ[ ℓ ] , null∥∥♯ _

    opaque
      body : Formula S 3
      body = ∃̇ (appC F (suc (suc zero)) zero ∧̇ appC H zero (suc zero))

      read : (x z p : S) → ⟨ (z ∷ x ∷ p ∷ []) ⊨ body ⟩♯ → ⟨ Chain x z ⟩♯
      read x z p = map♯ (λ t → t .fst
        , subst ⟨_⟩♯ (appC-adequate F (suc (suc zero)) zero (t .fst ∷ z ∷ x ∷ p ∷ [])) (t .snd .fst)
        , subst ⟨_⟩♯ (appC-adequate H zero (suc zero) (t .fst ∷ z ∷ x ∷ p ∷ [])) (t .snd .snd))

      fill : (x z p : S) → ⟨ Chain x z ⟩♯ → ⟨ (z ∷ x ∷ p ∷ []) ⊨ body ⟩♯
      fill x z p = map♯ (λ t → t .fst
        , subst ⟨_⟩♯ (sym (appC-adequate F (suc (suc zero)) zero (t .fst ∷ z ∷ x ∷ p ∷ []))) (t .snd .fst)
        , subst ⟨_⟩♯ (sym (appC-adequate H zero (suc zero) (t .fst ∷ z ∷ x ∷ p ∷ []))) (t .snd .snd))

    module Composite = Relation D C body Chain read fill

    pathV : (a b : V♯) → hProp (ℓ-suc ℓ)
    pathV a b = (a ≡ b) , trunc a b

  K : S
  K = Composite.rel

  K-out : (x z : S) → pr (x .fst) (z .fst) ∈ᵗ K .fst → ∥ Σ[ y ∶ S ] Link x z y ∥♯[ ℓ ]
  K-out = Composite.pair-out

  K-in : (x y z : S) → x .fst ∈ᵗ D .fst → z .fst ∈ᵗ C .fst
       → pr (x .fst) (y .fst) ∈ᵗ F .fst → pr (y .fst) (z .fst) ∈ᵗ H .fst
       → pr (x .fst) (z .fst) ∈ᵗ K .fst
  K-in x y z mx mz hf hh = Composite.into x z mx mz ∣ y , (hf , hh) ∣♯

  γK : Vec S 2
  γK = K ∷ D ∷ []

  svK : ⟨ γK ⊨ svAt zero ⟩♯
  svK = svAt-in zero γK (λ x y y' p q →
    rec♯ (pathV (y .fst) (y' .fst)) (λ P d f → sep P d _ _ f)
      (λ w → rec♯ (pathV (y .fst) (y' .fst)) (λ P d f → sep P d _ _ f)
        (λ w' → svAt-out zero γH svH (w .fst) y y' (w .snd .snd)
            (subst (λ t → pr t (y' .fst) ∈ᵗ H .fst)
              (sym (svAt-out zero γF svF x (w .fst) (w' .fst) (w .snd .fst) (w' .snd .fst)))
              (w' .snd .snd)))
        (K-out x y' q))
      (K-out x y p))

  ijK : ⟨ γK ⊨ injAt zero ⟩♯
  ijK = injAt-in zero γK (λ y x x' p q →
    rec♯ (pathV (x .fst) (x' .fst)) (λ P d f → sep P d _ _ f)
      (λ w → rec♯ (pathV (x .fst) (x' .fst)) (λ P d f → sep P d _ _ f)
        (λ w' → injAt-out zero γF ijF (w .fst) x x' (w .snd .fst)
            (subst (λ t → pr (x' .fst) t ∈ᵗ F .fst)
              (sym (injAt-out zero γH ijH y (w .fst) (w' .fst) (w .snd .snd) (w' .snd .snd)))
              (w' .snd .fst)))
        (K-out x' y q))
      (K-out x y p))

  dmK : ⟨ γK ⊨ domAt zero (suc zero) ⟩♯
  dmK = domAt-intro zero (suc zero) γK (λ x → fwd x , bwd x)
    where
    fwd : (x : S) → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯[ ℓ ] → x .fst ∈ᵗ D .fst
    fwd x = rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
      (λ t → rec♯ ((x .fst ∈ D .fst) .fst) ((x .fst ∈ D .fst) .snd)
        (λ w → domAt-out zero (suc zero) γF dmF x (w .fst) (w .snd .fst))
        (K-out x (t .fst) (t .snd)))
    bwd : (x : S) → x .fst ∈ᵗ D .fst → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯[ ℓ ]
    bwd x mx = rec♯ ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ K .fst) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ w → map♯
        (λ z → z .fst , K-in x (w .fst) (z .fst) mx (ranH (w .fst) (z .fst) (z .snd)) (w .snd) (z .snd))
        (domAt-in zero (suc zero) γH dmH (w .fst) (ranF x (w .fst) (w .snd))))
      (domAt-in zero (suc zero) γF dmF x mx)

  ranK : (x z : S) → pr (x .fst) (z .fst) ∈ᵗ K .fst → z .fst ∈ᵗ C .fst
  ranK x z h = rec♯ ((z .fst ∈ C .fst) .fst) ((z .fst ∈ C .fst) .snd)
    (λ w → ranH (w .fst) z (w .snd .snd)) (K-out x z h)

  private module Sm = Small K D C svK dmK ijK ranK
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InclGraph (D C : S) (sub : (z : V♯) → z ∈ᵗ D .fst → z ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    M : DefinableMap
    M = record
      { dom = D ; cod = C
      ; fn = λ x _ → x
      ; into = λ x mx → sub (x .fst) mx
      ; graph = var zero ≐ var (suc zero)
      ; defines = λ _ _ → refl
      ; only = λ _ _ _ h → Σ≡Prop (λ w → (isL w) .snd) h }

    module I = DefinableInj M (λ _ _ _ _ e → e) using ( F; code )

  opaque
    G : S
    G = I.F

  opaque
    unfolding G
    code : InjCode G D C
    code = I.code

  private module Sm = Small G D C (code .fst) (code .snd .fst) (code .snd .snd .fst) (code .snd .snd .snd)
```

</div>
</details>

```agda
inclusion-coded : (a b : S) → ((z : V♯) → z ∈ᵗ a .fst → z ∈ᵗ b .fst) → InjL a b
inclusion-coded a b sub = ∣ I.G , I.code ∣♯
  where module I = InclGraph a b sub

injl-trans : (a b c : S) → InjL a b → InjL b c → InjL a c
injl-trans a b c u v = rec♯ ∥ Σ[ F ∶ S ] InjCode F a c ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (λ s → rec♯ ∥ Σ[ F ∶ S ] InjCode F a c ∥♯ₚ[ ℓ ] (null∥∥♯ _) (step s) v) u
  where
  step : Σ[ F ∶ S ] InjCode F a b → Σ[ H ∶ S ] InjCode H b c → InjL a c
  step (F , svF , dmF , ijF , ranF) (H , svH , dmH , ijH , ranH) =
    ∣ K.K , (K.svK , K.dmK , K.ijK , K.ranK) ∣♯
    where
    module K = Comp a b c F H svF dmF ijF ranF svH dmH ijH ranH
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OrdIncl (C : S) (oC : IsOrd (C .fst)) (D : S) (D∈C : D .fst ∈ᵗ C .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open InclGraph D C (λ _ z∈D → oC .fst z∈D D∈C) public
```

</div>
</details>

