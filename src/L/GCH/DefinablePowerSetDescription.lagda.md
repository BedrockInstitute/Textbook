```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the definable power set
<!--zh-->
# 可定义幂集的 Δ₀ 描述
<!--ja-->
# 定義可能冪集合の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter describes by a bounded formula the definable power set of a constructible stage, the collection of its subsets that are first-order definable over it with parameters from it (`𝒟ₒ`{.Agda}), and proves the description correct in both directions (`def-sound`{.Agda} and `def-complete`{.Agda}) relative to the description of the satisfaction table. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用有界公式描述可构造层的可定义幂集，即该层中在其上以其元素为参数一阶可定义的全部子集 (`𝒟ₒ`{.Agda})，并相对于满足关系表的描述，证明该描述在两个方向上都正确 (`def-sound`{.Agda} 与 `def-complete`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能段階の定義可能冪集合、すなわちその段階の要素をパラメータとして一階定義可能な部分集合全体 (`𝒟ₒ`{.Agda}) を有界論理式で記述し、充足関係表の記述に相対して、この記述が両方向で正しいことを証明する (`def-sound`{.Agda} と `def-complete`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.DefinablePowerSetDescription {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Coding.Model {ℓ} Ωr using ( prAtL; container )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( asConst; defSet-Sat )
open import L.Coding.DefinablePowerSet {ℓ} Ωr using ( envOne )
open import L.Coding.CodeSet {ℓ} Ωr using ( keyS; key∈AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( module Table; val-at )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.Quantification {ℓ} Ωr using
  ( sh; i0; i1; i3; i6; f0; f1; down
  ; sndEx; sndAll; sndEx-out; sndAll-in; fillSnd; useSnd
  ; pr-out; pr-in; sndS )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ωr using ( module Alphabet )
open import L.GCH.SatisfactionDescription {ℓ} Ωr using ( satAt; module SatRead; module Match )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = recΩ (Path♯ u v , nullPath u v) f t
```

```agda
singleOf : ∀ {j} → Fin j → Fin j → Fin j → Formula S j
singleOf e N0 z = ∀̇∈ (var e) (prAtL i0 (sh 1 N0) (sh 1 z)) ∧̇ ∃̇∈ (var e) (prAtL i0 (sh 1 N0) (sh 1 z))

definesB : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Formula S j
definesB x w y N0 =
    ∀̇∈ (var x) ((var i0 ∈̇ var (sh 1 w)) ∧̇ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1))
  ∧̇ ∀̇∈ (var w) (∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⇒̇ (var i0 ∈̇ var (sh 1 x)))

memAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
memAt v w T C N =
  ∀̇∈ (var v) (∃̇∈ (var (sh 1 C)) (sndEx i0 (sh 2 (N f1))
    (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))))))

allAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
allAt v w T C N =
  ∀̇∈ (var C) (sndAll i0 (sh 1 (N f1))
    (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))))))
```

```agda
opaque
  defAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
  defAt v w T C N = memAt v w T C N ∧̇ allAt v w T C N

opaque
  unfolding defAt

  Δ₀-defAt : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) → Δ₀ (defAt v w T C N)
  Δ₀-defAt v w T C N = checkΔ₀ (defAt v w T C N) tt

  defAt-out : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
            → ⟨ γ ⊨ defAt v w T C N ⟩♯ → ⟨ γ ⊨ memAt v w T C N ⟩♯ × ⟨ γ ⊨ allAt v w T C N ⟩♯
  defAt-out v w T C N γ h = h

  defAt-in : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
           → ⟨ γ ⊨ memAt v w T C N ⟩♯ → ⟨ γ ⊨ allAt v w T C N ⟩♯ → ⟨ γ ⊨ defAt v w T C N ⟩♯
  defAt-in v w T C N γ h1 h2 = h1 , h2
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (e N0 z : Fin j) (δ : Vec S j) (q0 : (lookup N0 δ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    E = (lookup e δ) .fst
    Z = (lookup z δ) .fst

  singleOf-out : ⟨ δ ⊨ singleOf e N0 z ⟩♯ → E ≡ envOne Z
  singleOf-out (hall , hex) = extensionality E (envOne Z) fwd bwd
    where
    fwd : (y : V♯) → y ∈ᵗ E → y ∈ᵗ envOne Z
    fwd y hy = ∣ lift zero , sym (pr-out i0 (sh 1 N0) (sh 1 z) (down (lookup e δ) y hy ∷ δ) (hall (down (lookup e δ) y hy) hy)
                                 ∙ cong (λ a → pr a Z) q0) ∣♯
    bwd : (y : V♯) → y ∈ᵗ envOne Z → y ∈ᵗ E
    bwd y = recΩ (y ∈ E)
      (λ { (lift zero , qy) → recΩ (y ∈ E)
        (λ { (y' , (y'∈ , hy')) →
          subst (λ u → u ∈ᵗ E)
            (pr-out i0 (sh 1 N0) (sh 1 z) (y' ∷ δ) hy' ∙ cong (λ a → pr a Z) q0 ∙ qy) y'∈ })
        hex
         ; (lift (suc ()) , _) })
```

```agda
  singleOf-in : E ≡ envOne Z → ⟨ δ ⊨ singleOf e N0 z ⟩♯
  singleOf-in q =
      (λ y hy → pr-in i0 (sh 1 N0) (sh 1 z) (y ∷ δ)
         (recP (y .fst) (pr ((lookup N0 δ) .fst) Z)
           (λ { (lift zero , qy) → sym qy ∙ cong (λ a → pr a Z) (sym q0) ; (lift (suc ()) , _) })
           (subst (λ u → y .fst ∈ᵗ u) q hy)))
    , ∣ yS , ( subst (λ u → pr (# 0) Z ∈ᵗ u) (sym q) ∣ lift zero , refl ∣♯
             , pr-in i0 (sh 1 N0) (sh 1 z) (yS ∷ δ) (cong (λ a → pr a Z) (sym q0)) ) ∣♯
    where
    yS : S
    yS = down (lookup e δ) (pr (# 0) Z) (subst (λ u → pr (# 0) Z ∈ᵗ u) (sym q) ∣ lift zero , refl ∣♯)
```

</div>
</details>

```agda
Cuts : (X Wv Y : V♯) → Type (ℓ-suc ℓ)
Cuts X Wv Y = ((z : S) → z .fst ∈ᵗ X → (z .fst ∈ᵗ Wv) × (envOne (z .fst) ∈ᵗ Y))
            × ((z : S) → z .fst ∈ᵗ Wv → envOne (z .fst) ∈ᵗ Y → z .fst ∈ᵗ X)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (x w y N0 : Fin j) (δ : Vec S j) (q0 : (lookup N0 δ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    X = (lookup x δ) .fst
    Wv = (lookup w δ) .fst
    Y = (lookup y δ) .fst

    YS = lookup y δ

    one-out : (z : S) → ⟨ (z ∷ δ) ⊨ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⟩♯ → envOne (z .fst) ∈ᵗ Y
    one-out z = recΩ (envOne (z .fst) ∈ Y)
      (λ { (e , (e∈ , he)) → subst (λ u → u ∈ᵗ Y) (singleOf-out i0 (sh 2 N0) i1 (e ∷ z ∷ δ) q0 he) e∈ })

    one-in : (z : S) → envOne (z .fst) ∈ᵗ Y → ⟨ (z ∷ δ) ⊨ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⟩♯
    one-in z h = ∣ down YS (envOne (z .fst)) h , (h , singleOf-in i0 (sh 2 N0) i1 (down YS (envOne (z .fst)) h ∷ z ∷ δ) q0 refl) ∣♯

  definesB-out : ⟨ δ ⊨ definesB x w y N0 ⟩♯ → Cuts X Wv Y
  definesB-out (h1 , h2) = (λ z hz → h1 z hz .fst , one-out z (h1 z hz .snd)) , (λ z hw he → h2 z hw (one-in z he))

  definesB-in : Cuts X Wv Y → ⟨ δ ⊨ definesB x w y N0 ⟩♯
  definesB-in (o , i) = (λ z hz → o z hz .fst , one-in z (o z hz .snd)) , (λ z hw he → i z hw (one-out z he))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Read {m : ℕ} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Vv = (lookup v γ) .fst
    Wv = (lookup w γ) .fst
    Tv = (lookup T γ) .fst

    Cv = (lookup C γ) .fst
    N1v = (lookup (N f1) γ) .fst

  mem-out : ⟨ γ ⊨ memAt v w T C N ⟩♯ → (x : S) → x .fst ∈ᵗ Vv
          → ∥ Σ[ c ∶ S ] Σ[ p ∶ S ] Σ[ y ∶ S ]
              ((c .fst ∈ᵗ Cv) × ((c .fst ≡ pr (# 1) (p .fst)) × ((pr (c .fst) (y .fst) ∈ᵗ Tv) × Cuts (x .fst) Wv (y .fst)))) ∥♯[ ℓ ]
  mem-out h x x∈ = bind♯ (h x x∈)
    (λ { (c , (c∈ , hc)) → bind♯
      (sndEx-out i0 (sh 2 (N f1)) (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0))))) (c ∷ x ∷ γ) hc)
      (λ { (p , s , (ec , he)) → bind♯ he
        (λ { (e , (e∈ , hy)) → map♯
          (λ { (y , s' , (ee , hd)) →
            c , p , y , ( c∈ , ( ec ∙ cong (λ a → pr a (p .fst)) (tg f1)
                        , ( subst (λ u → u ∈ᵗ Tv) ee e∈
                          , definesB-out i6 (sh 7 w) i0 (sh 7 (N f0)) (y ∷ s' ∷ e ∷ p ∷ s ∷ c ∷ x ∷ γ) (tg f0) hd ) ) ) })
          (sndEx-out i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0))) (e ∷ p ∷ s ∷ c ∷ x ∷ γ) hy) }) }) })
```

```agda
  mem-in : ((x : S) → x .fst ∈ᵗ Vv
            → ∥ Σ[ c ∶ S ] Σ[ p ∶ S ] Σ[ y ∶ S ]
                ((c .fst ∈ᵗ Cv) × ((c .fst ≡ pr (# 1) (p .fst)) × ((pr (c .fst) (y .fst) ∈ᵗ Tv) × Cuts (x .fst) Wv (y .fst)))) ∥♯[ ℓ ])
         → ⟨ γ ⊨ memAt v w T C N ⟩♯
  mem-in g x x∈ = map♯
    (λ { (c , p , y , (c∈ , (ec , (e∈ , cuts)))) →
      let ec' : c .fst ≡ pr N1v (p .fst)
          ec' = ec ∙ cong (λ a → pr a (p .fst)) (sym (tg f1))
          δ4 = p ∷ container c (lookup (N f1) γ) p ec' .fst ∷ c ∷ x ∷ γ
          eS = down (lookup T γ) (pr (c .fst) (y .fst)) e∈

          δ7 = y ∷ container eS c y refl .fst ∷ eS ∷ δ4
      in c , ( c∈ , fillSnd i0 (c ∷ x ∷ γ) (lookup (N f1) γ) p ec'
                 (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))))
                 ∣ eS , ( e∈ , fillSnd i0 (eS ∷ δ4) c y refl (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))
                              (definesB-in i6 (sh 7 w) i0 (sh 7 (N f0)) δ7 (tg f0) cuts) i3 refl ) ∣♯

                 (sh 2 (N f1)) refl ) })
    (g x x∈)
```

```agda
  all-out : ⟨ γ ⊨ allAt v w T C N ⟩♯ → (c p : S) → c .fst ∈ᵗ Cv → c .fst ≡ pr (# 1) (p .fst)
          → ∥ Σ[ y ∶ S ] Σ[ x ∶ S ] ((pr (c .fst) (y .fst) ∈ᵗ Tv) × ((x .fst ∈ᵗ Vv) × Cuts (x .fst) Wv (y .fst))) ∥♯[ ℓ ]
  all-out h c p c∈ ec = bind♯
    (useSnd i0 (c ∷ γ) (lookup (N f1) γ) p ec'
      (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0))))))
      (sh 1 (N f1)) refl (h c c∈))
    (λ { (e , (e∈ , hy)) → bind♯
      (sndEx-out i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))) (e ∷ δ3) hy)
      (λ { (y , s' , (ee , hx)) → map♯

        (λ { (x , (x∈ , hd)) →
          y , x , ( subst (λ u → u ∈ᵗ Tv) ee e∈
                  , ( x∈ , definesB-out i0 (sh 7 w) i1 (sh 7 (N f0)) (x ∷ y ∷ s' ∷ e ∷ δ3) (tg f0) hd ) ) })
        hx }) })
    where
    ec' : c .fst ≡ pr N1v (p .fst)

    ec' = ec ∙ cong (λ a → pr a (p .fst)) (sym (tg f1))
    δ3 : Vec S (3 + m)
    δ3 = p ∷ container c (lookup (N f1) γ) p ec' .fst ∷ c ∷ γ
```

```agda
  all-in : ((c p : S) → c .fst ∈ᵗ Cv → c .fst ≡ pr (# 1) (p .fst)
            → ∥ Σ[ y ∶ S ] Σ[ x ∶ S ] ((pr (c .fst) (y .fst) ∈ᵗ Tv) × ((x .fst ∈ᵗ Vv) × Cuts (x .fst) Wv (y .fst))) ∥♯[ ℓ ])
         → ⟨ γ ⊨ allAt v w T C N ⟩♯
  all-in g c c∈ = sndAll-in' (λ p s s∈ p∈ ec →
    map♯ (λ { (y , x , (e∈ , (x∈ , cuts))) →

      let eS = down (lookup T γ) (pr (c .fst) (y .fst)) e∈
          δ6 = y ∷ container eS c y refl .fst ∷ eS ∷ p ∷ s ∷ c ∷ γ
      in eS , ( e∈ , fillSnd i0 (eS ∷ p ∷ s ∷ c ∷ γ) c y refl (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0))))
                       ∣ x , (x∈ , definesB-in i0 (sh 7 w) i1 (sh 7 (N f0)) (x ∷ δ6) (tg f0) cuts) ∣♯ i3 refl ) })
      (g c p c∈ (ec ∙ cong (λ a → pr a (p .fst)) (tg f1))))

    where
    sndAll-in' = sndAll-in i0 (sh 1 (N f1))
      (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))))) (c ∷ γ)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefRead {m : ℕ} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N) (hs : ⟨ γ ⊨ satAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  open Match W

  private module SR = SatRead T w C E N γ W qw tg hs
  private module RD = Read v w T C N γ tg
  private module DA = DefOf (W .fst)
  private
    Vv = (lookup v γ) .fst
    Wv = (lookup w γ) .fst

    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst

    toS : Formula Ab 1 → Formula S 1
    toS = mapFo (asConst W)

    valOf : (ψ : Formula Ab 1) (c y : S) → c .fst ≡ (keyS W ψ) .fst → pr (c .fst) (y .fst) ∈ᵗ Tv
          → y .fst ≡ (Sat W (toS ψ)) .fst
    valOf ψ c y qc h = SR.T-out c y h .snd ∙ cong (λ p → p .fst) (val-at W W ψ c (SR.T-out c y h .fst) qc)
```

```agda
    inSat : (ψ : Formula Ab 1) (q : Ab) → ⟨ DA.smallSat ψ q ⟩
          → envOne (ι q) ∈ᵗ (Sat W (toS ψ)) .fst
    inSat ψ q hq = subst ⟨_⟩♯ (defSet-Sat W ψ q) ∣ (q , hq) , refl ∣♯

    cut≡ : (ψ : Formula Ab 1) (x : S) → Cuts (x .fst) Wv ((Sat W (toS ψ)) .fst) → DA.defSet ψ ≡ x .fst
    cut≡ ψ x (o , i) = extensionality (DA.defSet ψ) (x .fst) fwd bwd
      where
      fwd : (z : V♯) → z ∈ᵗ DA.defSet ψ → z ∈ᵗ x .fst
      fwd z = recΩ (z ∈ x .fst)
        (λ { ((q , hq) , e) →
          i (down W z (subst (λ u → u ∈ᵗ W .fst) e (ι∈ q)))
            (subst (λ u → z ∈ᵗ u) (sym qw) (subst (λ u → u ∈ᵗ W .fst) e (ι∈ q)))
            (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) e (inSat ψ q hq)) })

      bwd : (z : V♯) → z ∈ᵗ x .fst → z ∈ᵗ DA.defSet ψ
      bwd z hz =
        let zS = down x z hz
            zW = subst (λ u → z ∈ᵗ u) qw (o zS hz .fst)
            fib = ∈-asFiber zW

        in subst (λ u → u ∈ᵗ DA.defSet ψ) (fib .snd)
             (subst ⟨_⟩♯ (sym (defSet-Sat W ψ (fib .fst)))
               (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) (sym (fib .snd)) (o zS hz .snd)))
```

```agda
    cuts-of : (ψ : Formula Ab 1) (x : S) → DA.defSet ψ ≡ x .fst → Cuts (x .fst) Wv ((Sat W (toS ψ)) .fst)
    cuts-of ψ x e = o , i
      where
      o : (z : S) → z .fst ∈ᵗ x .fst → (z .fst ∈ᵗ Wv) × (envOne (z .fst) ∈ᵗ (Sat W (toS ψ)) .fst)
      o z hz = recΩ (z .fst ∈ Wv)
                 (λ { ((q , hq) , eq) → subst (λ u → z .fst ∈ᵗ u) (sym qw) (subst (λ u → u ∈ᵗ W .fst) eq (ι∈ q)) })
                 (subst (λ u → z .fst ∈ᵗ u) (sym e) hz)
             , recΩ (envOne (z .fst) ∈ (Sat W (toS ψ)) .fst)
                 (λ { ((q , hq) , eq) → subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) eq (inSat ψ q hq) })
                 (subst (λ u → z .fst ∈ᵗ u) (sym e) hz)
      i : (z : S) → z .fst ∈ᵗ Wv → envOne (z .fst) ∈ᵗ (Sat W (toS ψ)) .fst → z .fst ∈ᵗ x .fst

      i z hw he =
        let fib = ∈-asFiber (subst (λ u → z .fst ∈ᵗ u) qw hw)
        in subst (λ u → z .fst ∈ᵗ u) e
             (subst (λ u → u ∈ᵗ DA.defSet ψ) (fib .snd)
               (subst ⟨_⟩♯ (sym (defSet-Sat W ψ (fib .fst)))

                 (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) (sym (fib .snd)) he)))
```

```agda
  def-sound : ⟨ γ ⊨ defAt v w T C N ⟩♯ → Vv ≡ 𝒟ₒ (W .fst)
  def-sound hd = extensionality Vv (𝒟ₒ (W .fst)) fwd bwd
    where
    hm = defAt-out v w T C N γ hd .fst
    ha = defAt-out v w T C N γ hd .snd

    fwd : (x : V♯) → x ∈ᵗ Vv → x ∈ᵗ 𝒟ₒ (W .fst)
    fwd x hx = recΩ (x ∈ 𝒟ₒ (W .fst))
      (λ { (c , p , y , (c∈ , (ec , (e∈ , cuts)))) → recΩ (x ∈ 𝒟ₒ (W .fst))
        (λ { (ψ , qp) →
          𝒟ₒ-intro (W .fst) x ∣ ψ , cut≡ ψ xS

            (subst (λ u → Cuts x Wv u) (valOf ψ c y (ec ∙ cong (pr (# 1)) qp) e∈) cuts) ∣♯ })
        (decodeAll c (SR.C-out c c∈) 1 (p .fst) ec) })
      (RD.mem-out hm xS hx)
      where
      xS : S

      xS = down (lookup v γ) x hx

    bwd : (x : V♯) → x ∈ᵗ 𝒟ₒ (W .fst) → x ∈ᵗ Vv
    bwd x hx = recΩ (x ∈ Vv)
      (λ { (ψ , e) → recΩ (x ∈ Vv)
        (λ { (y , x' , (e∈ , (x'∈ , cuts))) →
          subst (λ u → u ∈ᵗ Vv)

            (sym (cut≡ ψ x' (subst (λ u → Cuts (x' .fst) Wv u) (valOf ψ (keyS W ψ) y refl e∈) cuts)) ∙ e)
            x'∈ })
        (RD.all-out ha (keyS W ψ) (sndS (keyS W ψ) (# 1) (cd ψ) refl) (SR.C-in (keyS W ψ) (key∈AllCodes W ψ)) refl) })
      (𝒟ₒ-inv (W .fst) x hx)
```

```agda
  def-complete : Vv ≡ 𝒟ₒ (W .fst) → ⟨ γ ⊨ defAt v w T C N ⟩♯
  def-complete qv = defAt-in v w T C N γ mem all
    where

    entry : (ψ : Formula Ab 1) → Σ[ y ∶ S ] ((pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv) × (y .fst ≡ (Sat W (toS ψ)) .fst))
    entry ψ = Table.val W W (keyS W ψ) (key∈AllCodes W ψ)
            , ( SR.T-in (keyS W ψ) (key∈AllCodes W ψ)
              , cong (λ p → p .fst) (val-at W W ψ (keyS W ψ) (key∈AllCodes W ψ) refl) )

    mem : ⟨ γ ⊨ memAt v w T C N ⟩♯
    mem = RD.mem-in (λ x x∈ → map♯
      (λ { (ψ , e) →
        keyS W ψ , sndS (keyS W ψ) (# 1) (cd ψ) refl , entry ψ .fst
        , ( SR.C-in (keyS W ψ) (key∈AllCodes W ψ)

          , ( refl
            , ( entry ψ .snd .fst
              , subst (λ u → Cuts (x .fst) Wv u) (sym (entry ψ .snd .snd)) (cuts-of ψ x e) ) ) ) })
      (𝒟ₒ-inv (W .fst) (x .fst) (subst (λ u → x .fst ∈ᵗ u) qv x∈)))

    all : ⟨ γ ⊨ allAt v w T C N ⟩♯
    all = RD.all-in (λ c p c∈ ec → map♯
      (λ { (ψ , qp) →
        let qc : c .fst ≡ (keyS W ψ) .fst
            qc = ec ∙ cong (pr (# 1)) qp

            xS : S
            xS = down (lookup v γ) (DA.defSet ψ)
                   (subst (λ u → DA.defSet ψ ∈ᵗ u) (sym qv) (𝒟ₒ-intro (W .fst) (DA.defSet ψ) ∣ ψ , refl ∣♯))
        in entry ψ .fst , xS
         , ( subst (λ u → pr u ((entry ψ .fst) .fst) ∈ᵗ Tv) (sym qc) (entry ψ .snd .fst)

           , ( subst (λ u → DA.defSet ψ ∈ᵗ u) (sym qv) (𝒟ₒ-intro (W .fst) (DA.defSet ψ) ∣ ψ , refl ∣♯)
             , subst (λ u → Cuts (DA.defSet ψ) Wv u) (sym (entry ψ .snd .snd)) (cuts-of ψ xS refl) ) ) })
      (decodeAll c (SR.C-out c c∈) 1 (p .fst) ec))
```

</div>
</details>

```agda
def-sound : ∀ {m} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
          → (lookup w γ) .fst ≡ W .fst → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
          → ⟨ γ ⊨ defAt v w T C N ⟩♯ → (lookup v γ) .fst ≡ 𝒟ₒ (W .fst)
def-sound v w T C E N γ W qw tg hs = DefRead.def-sound v w T C E N γ W qw tg hs

def-complete : ∀ {m} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
             → (lookup w γ) .fst ≡ W .fst → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
             → (lookup v γ) .fst ≡ 𝒟ₒ (W .fst) → ⟨ γ ⊨ defAt v w T C N ⟩♯
def-complete v w T C E N γ W qw tg hs = DefRead.def-complete v w T C E N γ W qw tg hs
```
