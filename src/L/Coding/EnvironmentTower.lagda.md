```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The tower of environment sets
<!--zh-->
# 环境集之塔
<!--ja-->
# 環境集合の塔
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter constructs the environment tower, the set of pairs of each numeral with the set of all environments of that length over a fixed constructible set, and describes it by the bounded formula `towerAt`{.Agda}. It reads the zero and successor entries of the tower and proves that satisfying `towerAt`{.Agda} agrees with the construction. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章构造环境塔，即对每个数码，把它与固定可构造集合上该长度的全体环境之集配成对而得的集合，并用有界公式 `towerAt`{.Agda} 描述它。本章读取塔的零项与后继项，并证明满足 `towerAt`{.Agda} 与该构造相一致。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は環境の塔を構成する。これは、各数項について、それと固定した構成可能集合上のその長さの全環境の集合との対を集めた集合であり、有界な論理式 `towerAt`{.Agda} で記述する。塔の零の項目と後者の項目を読み取り、`towerAt`{.Agda} を満たすことがこの構成と一致することを証明する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.EnvironmentTower {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; bind♯; isNull∥∥♯; null⊥
        ; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ⊥̇; ∃̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; ∈-induction; extensionality )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_; sucV; self∈sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Environment {ℓ} Ωr using ( env; cons )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; prʟ; prʟ-fst; container )
open import L.Coding.Expressions {ℓ} Ωr using
  ( envSetAt; sucAtL; consAtL; consAtL-adequate; numL )
open import L.Coding.Quantification {ℓ} Ωr using
  ( i0; i1; i2; i3; sh; pr-out; pr-in; down; suc-out; suc-in
  ; i4; i5
  ; sndEx; bothEx; bothAll
  ; sndEx-out; bothEx-out; bothAll-in
  ; fillSnd; fillBoth; useBoth )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet; envSet-in; envSet-out; envS; Ix )
open import L.Coding.EnvironmentAgreement {ℓ} Ωr using ( module Ambient; module AmbientHolds )
open import L.Recursion {ℓ} Ωr using ( smallDom )
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ; ω-specL )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  recEmpty : ∀ {ℓx} {X : Type ℓx} → (X → ⊥₀) → ∥ X ∥♯[ ℓ ] → ⊥₀
  recEmpty f t = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ x → lift (f x)) t .lower
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Tower (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  entry : ℕ → S
  entry n = prʟ (numeralL n) (envSet W n)

  private
    dom : Σ[ d ∶ S ] ((k : Lift {ℓ-zero} {ℓ} ℕ) → (entry (lower k)) .fst ∈ᵗ d .fst)
    dom = smallDom (Lift {ℓ-zero} {ℓ} ℕ) (λ k → entry (lower k))

    towerFo : Formula S 1
    towerFo = ∃̇ (∃̇ (∃̇ ( (var i2 ≐ con W)
                      ∧̇ ( prAtL i3 i1 i0
                      ∧̇ ( (var i1 ∈̇ con ωʟ)
                      ∧̇ envSetAt i0 i1 i2 )))))

  opaque
    tower : S
    tower = hasSeparationL (dom .fst) towerFo .fst .fst

    tower-mem : (x : S)
              → (x ∈ˢ tower) ≡ ((x ∈ˢ dom .fst) ∧̃ ((x ∷ []) ⊨ towerFo))
    tower-mem = hasSeparationL (dom .fst) towerFo .fst .snd

  private
    holdsAt : (n : ℕ) → ⟨ (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ []) ⊨ envSetAt i0 i1 i2 ⟩♯
    holdsAt n = AmbientHolds.holds W (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ [])
                  i0 i1 i2 n refl (numeralL-fst n) refl

  tower-in : (n : ℕ) → (entry n) .fst ∈ᵗ tower .fst
  tower-in n = subst ⟨_⟩♯ (sym (tower-mem (entry n)))
    ( dom .snd (lift n)
    , ∣ W , ∣ numeralL n , ∣ envSet W n
      , ( refl
        , ( pr-in i3 i1 i0 (envSet W n ∷ numeralL n ∷ W ∷ entry n ∷ [])
              (prʟ-fst (numeralL n) (envSet W n))
          , ( subst ⟨_⟩♯ (sym (ω-specL (numeralL n))) ∣ lift n , refl ∣♯
            , holdsAt n ))) ∣♯ ∣♯ ∣♯ )

  tower-in′ : (n : ℕ) → pr (# n) ((envSet W n) .fst) ∈ᵗ tower .fst
  tower-in′ n = subst (λ u → u ∈ᵗ tower .fst)
    (prʟ-fst (numeralL n) (envSet W n) ∙ cong (λ u → pr u ((envSet W n) .fst)) (numeralL-fst n))
    (tower-in n)

  tower-out : (x : S) → x .fst ∈ᵗ tower .fst
            → ∥ Σ[ n ∶ ℕ ] (x .fst ≡ pr (# n) ((envSet W n) .fst)) ∥♯[ ℓ ]
  tower-out x hx = bind♯ (subst ⟨_⟩♯ (tower-mem x) hx .snd) byB
    where
    Goal : Type (ℓ-suc ℓ)
    Goal = ∥ Σ[ n ∶ ℕ ] (x .fst ≡ pr (# n) ((envSet W n) .fst)) ∥♯[ ℓ ]

    byB : Σ[ b ∶ S ] ⟨ (b ∷ x ∷ []) ⊨ ∃̇ (∃̇ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 )))) ⟩♯ → Goal
    byB (b , hb) = bind♯ hb byN
      where
      byN : Σ[ n ∶ S ] ⟨ (n ∷ b ∷ x ∷ []) ⊨ ∃̇ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 ))) ⟩♯ → Goal
      byN (n , hn) = bind♯ hn byE
        where
        byE : Σ[ F ∶ S ] ⟨ (F ∷ n ∷ b ∷ x ∷ []) ⊨ ( (var i2 ≐ con W)
                    ∧̇ ( prAtL i3 i1 i0
                    ∧̇ ( (var i1 ∈̇ con ωʟ)
                    ∧̇ envSetAt i0 i1 i2 ))) ⟩♯ → Goal
        byE (F , (qb , (hp , (hω , hE)))) = bind♯ (subst ⟨_⟩♯ (ω-specL n) hω) byK
          where
          xq : x .fst ≡ pr (n .fst) (F .fst)
          xq = pr-out i3 i1 i0 (F ∷ n ∷ b ∷ x ∷ []) hp

          byK : Σ[ k ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] (n .fst ≡ (numeralL (lower k)) .fst) → Goal
          byK (k , qn) = ∣ lower k , xq ∙ cong₂ pr (qn ∙ numeralL-fst (lower k)) Eq ∣♯
            where
            module Am = Ambient W (F ∷ n ∷ b ∷ x ∷ []) i0 i1 i2 (lower k)
                          (qn ∙ numeralL-fst (lower k)) qb hE using (into; outof)

            Eq : F .fst ≡ (envSet W (lower k)) .fst
            Eq = cong (λ p → p .fst) (extensionalL {a = F} {b = envSet W (lower k)}
              (λ z → hProp♯≡ (Am.into z) (Am.outof z)))
```

</div>
</details>

```agda
emptyAll : ∀ {m} → Fin m → Formula S m
emptyAll x = ∀̇∈ (var x) ⊥̇

sglEmpty : ∀ {m} → Fin m → Formula S m
sglEmpty F = ∃̇∈ (var F) (emptyAll i0) ∧̇ ∀̇∈ (var F) (emptyAll i0)

consImage : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
consImage F' F w =
    ∀̇∈ (var F') (∃̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F)) (consAtL i2 i1 i0)))
  ∧̇ ∀̇∈ (var F) (∀̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F')) (consAtL i0 i1 i2)))

private
  upBody downBody : ∀ {m} → Fin m → Formula S (8 + m)
  upBody w = sucAtL i5 i1 ∧̇ consImage i0 i4 (sh 8 w)
  downBody w = sucAtL i1 i5 ∧̇ consImage i4 i0 (sh 8 w)

towerUp : ∀ {m} → Fin m → Fin m → Formula S (4 + m)
towerUp E w = ∃̇∈ (var (sh 4 E)) (bothEx i0 (upBody w))

towerDown : ∀ {m} → Fin m → Fin m → Fin m → Formula S (4 + m)
towerDown E w N0 =
    ((var i1 ≐ var (sh 4 N0)) ∧̇ sglEmpty i0)
  ∨̇ ∃̇∈ (var (sh 4 E)) (bothEx i0 (downBody w))

towerAt : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
towerAt E w N0 =
    ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0))
  ∧̇ ( ∀̇∈ (var E) (bothAll i0 (towerUp E w))
    ∧̇ ∀̇∈ (var E) (bothAll i0 (towerDown E w N0)) )

Δ₀-towerAt : ∀ {m} (E w N0 : Fin m) → Δ₀ (towerAt E w N0)
Δ₀-towerAt E w N0 = checkΔ₀ (towerAt E w N0) tt
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module EnvFacts (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    ι : ⟪ W .fst ⟫ → V♯
    ι = ⟪ W .fst ⟫↪

    ι∈ : (q : ⟪ W .fst ⟫) → ι q ∈ᵗ W .fst
    ι∈ q = member (W .fst) q

    g0 : Ix W 0
    g0 ()

  noMembers→env0 : (z : V♯) → ((y : V♯) → y ∈ᵗ z → ⊥₀) → z ≡ (envS W g0) .fst
  noMembers→env0 z k = extensionality z ((envS W g0) .fst)
    (λ y hy → ⊥₀-rec (k y hy))
    (λ y hy → ⊥₀-rec (recEmpty (λ { (lift () , _) }) hy))

  envAny0-noMembers : (g : Ix W 0) (y : V♯) → y ∈ᵗ (envS W g) .fst → ⊥₀
  envAny0-noMembers g y = recEmpty (λ { (lift () , _) })

  envSet0-out : (z : V♯) → z ∈ᵗ (envSet W 0) .fst
              → (y : V♯) → y ∈ᵗ z → ⊥₀
  envSet0-out z hz y hy = recEmpty
    (λ { (g , e) → envAny0-noMembers g y (subst (λ u → y ∈ᵗ u) e hy) })
    (envSet-out W 0 (down (envSet W 0) z hz) hz)

  envSet0-in : (z : V♯) → ((y : V♯) → y ∈ᵗ z → ⊥₀) → z ∈ᵗ (envSet W 0) .fst
  envSet0-in z k = subst (λ u → u ∈ᵗ (envSet W 0) .fst) (sym (noMembers→env0 z k)) (envSet-in W g0)

  cons-env : (q : ⟪ W .fst ⟫) {k : ℕ} (g : Ix W k)
           → env (cons (ι q) (λ i → ι (g i))) ≡ (envS W (cons q g)) .fst
  cons-env q g = cong env (funExt (λ { zero → refl ; (suc i) → refl }))

  envCons∈ : {k : ℕ} (x : V♯) → x ∈ᵗ W .fst → (g : Ix W k)
           → env (cons x (λ i → ι (g i))) ∈ᵗ (envSet W (suc k)) .fst
  envCons∈ {k} x x∈ g =
    subst (λ u → u ∈ᵗ (envSet W (suc k)) .fst)
      (sym (cong (λ v → env (cons v (λ i → ι (g i)))) (sym (fib .snd)) ∙ cons-env (fib .fst) g))
      (envSet-in W (cons (fib .fst) g))
    where
    fib : Σ[ q ∶ ⟪ W .fst ⟫ ] (ι q ≡ x)
    fib = ∈-asFiber {z = x} {v = W .fst} x∈

  envSuc-in : {k : ℕ} (x e' : S) → x .fst ∈ᵗ W .fst → (g : Ix W k)
            → e' .fst ≡ env (cons (x .fst) (λ i → ι (g i)))
            → e' .fst ∈ᵗ (envSet W (suc k)) .fst
  envSuc-in {k} x e' x∈ g qe' =
    subst (λ u → u ∈ᵗ (envSet W (suc k)) .fst) (sym qe') (envCons∈ (x .fst) x∈ g)

  env-split : {k : ℕ} (g' : Ix W (suc k))
            → (envS W g') .fst ≡ env (cons (ι (g' zero)) (λ i → ι (g' (suc i))))
  env-split g' = cong env (funExt (λ { zero → refl ; (suc i) → refl }))

  envSuc-out : {k : ℕ} (e' : S) → e' .fst ∈ᵗ (envSet W (suc k)) .fst
             → ∥ Σ[ q ∶ ⟪ W .fst ⟫ ] Σ[ g ∶ Ix W k ]
                  (e' .fst ≡ env (cons (ι q) (λ i → ι (g i)))) ∥♯[ ℓ ]
  envSuc-out {k} e' h = map♯
    (λ { (g' , e) → g' zero , (λ i → g' (suc i)) , (e ∙ env-split g') })
    (envSet-out W (suc k) e' h)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ConsImageRead {m : ℕ} (F' F w : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open EnvFacts W
  private
    ι : ⟪ W .fst ⟫ → V♯
    ι = ⟪ W .fst ⟫↪

    ι∈' : (q : ⟪ W .fst ⟫) → ι q ∈ᵗ W .fst
    ι∈' q = member (W .fst) q

  consImage-out : (k : ℕ) → (lookup F γ) .fst ≡ (envSet W k) .fst
                → ⟨ γ ⊨ consImage F' F w ⟩♯ → (lookup F' γ) .fst ≡ (envSet W (suc k)) .fst
  consImage-out k qF (h1 , h2) = extensionality ((lookup F' γ) .fst) ((envSet W (suc k)) .fst) fwd bwd
    where
    fwd : (z : V♯) → z ∈ᵗ (lookup F' γ) .fst → z ∈ᵗ (envSet W (suc k)) .fst
    fwd z hz = recΩ (z ∈ (envSet W (suc k)) .fst)
      (λ { (x , (x∈ , hx)) → recΩ (z ∈ (envSet W (suc k)) .fst)
        (λ { (e , (e∈ , hc)) → recΩ (z ∈ (envSet W (suc k)) .fst)
          (λ { (g , qe) →
            envSuc-in x zS (subst (λ u → x .fst ∈ᵗ u) qw x∈) g
              (subst ⟨_⟩♯ (consAtL-adequate i2 i1 i0 (e ∷ x ∷ zS ∷ γ) (λ i → ι (g i)) qe) hc) })
          (envSet-out W k e (subst (λ u → e .fst ∈ᵗ u) qF e∈)) })
        hx })
      (h1 zS hz)
      where
      zS : S
      zS = down (lookup F' γ) z hz

    bwd : (z : V♯) → z ∈ᵗ (envSet W (suc k)) .fst → z ∈ᵗ (lookup F' γ) .fst
    bwd z hz = recΩ (z ∈ (lookup F' γ) .fst)
      (λ { (q , g , qz) → recΩ (z ∈ (lookup F' γ) .fst)
        (λ { (e' , (e'∈ , hc)) →
          subst (λ u → u ∈ᵗ (lookup F' γ) .fst)
            (subst ⟨_⟩♯ (consAtL-adequate i0 i1 i2 (e' ∷ xS q ∷ envS W g ∷ γ) (λ i → ι (g i)) refl) hc
             ∙ sym qz)
            e'∈ })
        (h2 (envS W g) (subst (λ u → (envS W g) .fst ∈ᵗ u) (sym qF) (envSet-in W g))
            (xS q) (subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈' q))) })
      (envSuc-out zS hz)
      where
      zS : S
      zS = down (envSet W (suc k)) z hz
      xS : ⟪ W .fst ⟫ → S
      xS q = ι q , isL-trans {x = W .fst} {y = ι q} (ι∈' q) (W .snd)

  consImage-in : (k : ℕ) → (lookup F γ) .fst ≡ (envSet W k) .fst
               → (lookup F' γ) .fst ≡ (envSet W (suc k)) .fst
               → ⟨ γ ⊨ consImage F' F w ⟩♯
  consImage-in k qF qF' = h1 , h2
    where
    h1 : (e' : S) → e' .fst ∈ᵗ (lookup F' γ) .fst
       → ⟨ (e' ∷ γ) ⊨ ∃̇∈ (var (sh 1 w)) (∃̇∈ (var (sh 2 F)) (consAtL i2 i1 i0)) ⟩♯
    h1 e' he' = map♯
      (λ { (q , g , qe') →
        let xS : S
            xS = ι q , isL-trans {x = W .fst} {y = ι q} (ι∈' q) (W .snd)
        in xS , ( subst (λ u → ι q ∈ᵗ u) (sym qw) (ι∈' q)
              , ∣ envS W g , ( subst (λ u → (envS W g) .fst ∈ᵗ u) (sym qF) (envSet-in W g)
                             , subst ⟨_⟩♯ (sym (consAtL-adequate i2 i1 i0 (envS W g ∷ xS ∷ e' ∷ γ) (λ i → ι (g i)) refl)) qe' ) ∣♯ ) })
      (envSuc-out e' (subst (λ u → e' .fst ∈ᵗ u) qF' he'))

    h2 : (e : S) → e .fst ∈ᵗ (lookup F γ) .fst → (x : S) → x .fst ∈ᵗ (lookup w γ) .fst
       → ⟨ (x ∷ e ∷ γ) ⊨ ∃̇∈ (var (sh 2 F')) (consAtL i0 i1 i2) ⟩♯
    h2 e he x hx = map♯
      (λ { (g , qe) →
        let m : env (cons (x .fst) (λ i → ι (g i))) ∈ᵗ (envSet W (suc k)) .fst
            m = envCons∈ (x .fst) (subst (λ u → x .fst ∈ᵗ u) qw hx) g
            e' : S
            e' = down (envSet W (suc k)) (env (cons (x .fst) (λ i → ι (g i)))) m
        in e' , ( subst (λ u → e' .fst ∈ᵗ u) (sym qF') m
                , subst ⟨_⟩♯ (sym (consAtL-adequate i0 i1 i2 (e' ∷ x ∷ e ∷ γ) (λ i → ι (g i)) qe)) refl ) })
      (envSet-out W k e (subst (λ u → e .fst ∈ᵗ u) qF he))
```

</div>
</details>

```agda
nn : ℕ → S
nn k = # k , numL k
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SglEmpty (W : S) {m : ℕ} (F : Fin m) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open EnvFacts W

  sglEmpty-out : ⟨ γ ⊨ sglEmpty F ⟩♯ → (lookup F γ) .fst ≡ (envSet W 0) .fst
  sglEmpty-out (hex , hall) = extensionality Fv ((envSet W 0) .fst) fwd bwd
    where
    Fv = (lookup F γ) .fst

    none : (z : S) → ⟨ (z ∷ γ) ⊨ emptyAll i0 ⟩♯ → (y : V♯) → y ∈ᵗ z .fst → ⊥₀
    none z k y hy = ⊥*-rec (k (down z y hy) hy)

    fwd : (z : V♯) → z ∈ᵗ Fv → z ∈ᵗ (envSet W 0) .fst
    fwd z hz = envSet0-in z (none (down (lookup F γ) z hz) (hall (down (lookup F γ) z hz) hz))

    bwd : (z : V♯) → z ∈ᵗ (envSet W 0) .fst → z ∈ᵗ Fv
    bwd z hz = recΩ (z ∈ Fv)
      (λ { (e , (e∈ , he)) →
        subst (λ u → u ∈ᵗ Fv)
          (noMembers→env0 (e .fst) (none e he) ∙ sym (noMembers→env0 z (envSet0-out z hz)))
          e∈ })
      hex

  sglEmpty-in : (lookup F γ) .fst ≡ (envSet W 0) .fst → ⟨ γ ⊨ sglEmpty F ⟩♯
  sglEmpty-in q =
      ∣ e0 , ( subst (λ u → e0 .fst ∈ᵗ u) (sym q) (envSet-in W (λ ()))
             , (λ y hy → lift (envAny0-noMembers (λ ()) (y .fst) hy)) ) ∣♯
    , (λ z hz y hy → lift (envSet0-out (z .fst) (subst (λ u → z .fst ∈ᵗ u) q hz) (y .fst) hy))
    where
    e0 : S
    e0 = envS W (λ ())
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TowerRead {m : ℕ} (E w N0 : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qN0 : (lookup N0 γ) .fst ≡ # 0)
  (h : ⟨ γ ⊨ towerAt E w N0 ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Ev = (lookup E γ) .fst

    hbase = h .fst
    hup = h .snd .fst
    hdown = h .snd .snd

  Entry : V♯ → V♯ → Type (ℓ-suc ℓ)
  Entry n F = ∥ Σ[ k ∶ ℕ ] ((n ≡ # k) × (F ≡ (envSet W k) .fst)) ∥♯[ ℓ ]

  private
    EntryP : V♯ → V♯ → hProp (ℓ-suc ℓ)
    EntryP n F = ∥ Σ[ k ∶ ℕ ] ((n ≡ # k) × (F ≡ (envSet W k) .fst)) ∥♯ₚ[ ℓ ]

    Z : V♯ → hProp (ℓ-suc ℓ)
    Z nv = ((n F : S) → n .fst ≡ nv → pr (n .fst) (F .fst) ∈ᵗ Ev → Entry (n .fst) (F .fst))
         , isPropΠ (λ n → isPropΠ (λ F → isPropΠ (λ _ → isPropΠ (λ _ →
             EntryP (n .fst) (F .fst) .snd))))

    nullZ : (nv : V♯) → isNull ℓ (Z nv)
    nullZ nv P d f n F qn p∈ = isNull∥∥♯ _ P d (λ p → f p n F qn p∈)

  entry-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev → Entry (n .fst) (F .fst)
  entry-out n F = ∈-induction Z nullZ step (n .fst) n F refl
    where
    step : (nv : V♯) → ((y : V♯) → y ∈ᵗ nv → ⟨ Z y ⟩) → ⟨ Z nv ⟩
    step nv IH n F qn p∈ = bind♯ (useBoth i0 (pS ∷ γ) n F refl (towerDown E w N0) (hdown pS p∈)) cases
      where
      pS : S
      pS = down (lookup E γ) (pr (n .fst) (F .fst)) p∈
      c = container pS n F refl
      δ : Vec S (4 + m)
      δ = F ∷ n ∷ c .fst ∷ pS ∷ γ

      cases : ((n .fst ≡ (lookup N0 γ) .fst) × ⟨ δ ⊨ sglEmpty i0 ⟩♯)
            ⊎ ⟨ δ ⊨ ∃̇∈ (var (sh 4 E)) (bothEx i0 (downBody w)) ⟩♯
            → Entry (n .fst) (F .fst)
      cases (inl (qn0 , hF)) = ∣ 0 , (qn0 ∙ qN0 , SglEmpty.sglEmpty-out W i0 δ hF) ∣♯
      cases (inr hs) = bind♯ hs
        (λ { (p' , (p'∈ , hb)) → bind♯ (bothEx-out i0 (downBody w) (p' ∷ δ) hb)
          (λ { (n' , F' , s' , (qp' , (hsuc , hci))) →
            let δ' = F' ∷ n' ∷ s' ∷ p' ∷ δ
                qsuc : n .fst ≡ sucV (n' .fst)
                qsuc = suc-out i1 i5 δ' hsuc
                n'∈ : n' .fst ∈ᵗ nv
                n'∈ = subst (λ u → n' .fst ∈ᵗ u) (sym qsuc ∙ qn) (self∈sucV (n' .fst))
            in map♯
              (λ { (k , (qk , qF')) →
                suc k , ( qsuc ∙ cong sucV qk
                        , ConsImageRead.consImage-out i4 i0 (sh 8 w) δ' W qw k qF' hci ) })
              (IH (n' .fst) n'∈ n' F' refl
                (subst (λ u → u ∈ᵗ Ev) qp' p'∈)) }) })

  entry-in : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
  entry-in 0 = recΩ (pr (# 0) ((envSet W 0) .fst) ∈ Ev)
    (λ { (p , (p∈ , hs)) → recΩ (pr (# 0) ((envSet W 0) .fst) ∈ Ev)
      (λ { (F , s , (qp , hF)) →
        subst (λ u → u ∈ᵗ Ev)
          (qp ∙ cong₂ pr qN0 (SglEmpty.sglEmpty-out W i0 (F ∷ s ∷ p ∷ γ) hF))
          p∈ })
      (sndEx-out i0 (sh 1 N0) (sglEmpty i0) (p ∷ γ) hs) })
    hbase
  entry-in (suc k) = recΩ (pr (# (suc k)) ((envSet W (suc k)) .fst) ∈ Ev)
    (λ { (p' , (p'∈ , hb)) → recΩ (pr (# (suc k)) ((envSet W (suc k)) .fst) ∈ Ev)
      (λ { (n' , F' , s' , (qp' , (hsuc , hci))) →
        let δ' = F' ∷ n' ∷ s' ∷ p' ∷ δ
        in subst (λ u → u ∈ᵗ Ev)
             (qp' ∙ cong₂ pr (suc-out i5 i1 δ' hsuc)
                             (ConsImageRead.consImage-out i0 i4 (sh 8 w) δ' W qw k refl hci))
             p'∈ })
      (bothEx-out i0 (upBody w) (p' ∷ δ) hb) })
    (useBoth i0 (pS ∷ γ) (nn k) (envSet W k) refl (towerUp E w) (hup pS (entry-in k)))
    where
    pS : S
    pS = down (lookup E γ) (pr (# k) ((envSet W k) .fst)) (entry-in k)
    c = container pS (nn k) (envSet W k) refl
    δ : Vec S (4 + m)
    δ = envSet W k ∷ nn k ∷ c .fst ∷ pS ∷ γ
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TowerHolds {m : ℕ} (E w N0 : Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst)
  (qN0 : (lookup N0 γ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Ev = (lookup E γ) .fst

    entry∈ : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
    entry∈ k = subst (λ u → pr (# k) ((envSet W k) .fst) ∈ᵗ u) (sym qE) (Tower.tower-in′ W k)

    entryS : (k : ℕ) → S
    entryS k = down (lookup E γ) (pr (# k) ((envSet W k) .fst)) (entry∈ k)

    read : (p : S) → p .fst ∈ᵗ Ev → ∥ Σ[ k ∶ ℕ ] (p .fst ≡ pr (# k) ((envSet W k) .fst)) ∥♯[ ℓ ]
    read p p∈ = Tower.tower-out W p (subst (λ u → p .fst ∈ᵗ u) qE p∈)

  holds : ⟨ γ ⊨ towerAt E w N0 ⟩♯
  holds = hbase , (hup , hdown)
    where
    hbase : ⟨ γ ⊨ ∃̇∈ (var E) (sndEx i0 (sh 1 N0) (sglEmpty i0)) ⟩♯
    hbase = ∣ entryS 0 , ( entry∈ 0
      , fillSnd i0 (entryS 0 ∷ γ) (lookup N0 γ) (envSet W 0)
          (cong (λ a → pr a ((envSet W 0) .fst)) (sym qN0))
          (sglEmpty i0)
          (SglEmpty.sglEmpty-in W i0
            (envSet W 0 ∷ container (lookup i0 (entryS 0 ∷ γ)) (lookup N0 γ) (envSet W 0)
               (cong (λ a → pr a ((envSet W 0) .fst)) (sym qN0)) .fst ∷ entryS 0 ∷ γ) refl)
          (sh 1 N0) refl ) ∣♯

    hup : (p : S) → p .fst ∈ᵗ Ev → ⟨ (p ∷ γ) ⊨ bothAll i0 (towerUp E w) ⟩♯
    hup p p∈ = bothAll-in i0 (towerUp E w) (p ∷ γ) (λ n F s s∈ n∈ F∈ e →
      recΩ ((F ∷ n ∷ s ∷ p ∷ γ) ⊨ towerUp E w)
        (λ { (k , qp) →
          let q = pr-inj (sym e ∙ qp)
              δ1 = entryS (suc k) ∷ F ∷ n ∷ s ∷ p ∷ γ
              c' = container (lookup i0 δ1) (nn (suc k)) (envSet W (suc k)) refl
              δ2 = envSet W (suc k) ∷ nn (suc k) ∷ c' .fst ∷ δ1
          in ∣ entryS (suc k) , ( entry∈ (suc k)
             , fillBoth i0 δ1 (nn (suc k)) (envSet W (suc k)) refl (upBody w)
                 ( suc-in i5 i1 δ2 (cong sucV (sym (q .fst)))
                 , ConsImageRead.consImage-in i0 i4 (sh 8 w) δ2 W qw k (q .snd) refl ) ) ∣♯ })
        (read p p∈))

    hdown : (p : S) → p .fst ∈ᵗ Ev → ⟨ (p ∷ γ) ⊨ bothAll i0 (towerDown E w N0) ⟩♯
    hdown p p∈ = bothAll-in i0 (towerDown E w N0) (p ∷ γ) (λ n F s s∈ n∈ F∈ e →
      recΩ ((F ∷ n ∷ s ∷ p ∷ γ) ⊨ towerDown E w N0)
        (λ { (0 , qp) →
          let q = pr-inj (sym e ∙ qp)
          in ∣ inl (q .fst ∙ sym qN0 , SglEmpty.sglEmpty-in W i0 (F ∷ n ∷ s ∷ p ∷ γ) (q .snd)) ∣♯
           ; (suc j , qp) →
          let q = pr-inj (sym e ∙ qp)
              δ1 = entryS j ∷ F ∷ n ∷ s ∷ p ∷ γ
              c' = container (lookup i0 δ1) (nn j) (envSet W j) refl
              δ2 = envSet W j ∷ nn j ∷ c' .fst ∷ δ1
          in ∣ inr ∣ entryS j , ( entry∈ j
             , fillBoth i0 δ1 (nn j) (envSet W j) refl (downBody w)
                 ( suc-in i1 i5 δ2 (q .fst)
                 , ConsImageRead.consImage-in i4 i0 (sh 8 w) δ2 W qw j refl (q .snd) ) ) ∣♯ ∣♯ })
        (read p p∈))
```

</div>
</details>

