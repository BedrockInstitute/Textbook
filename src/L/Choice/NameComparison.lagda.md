```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Comparing names inside the model
<!--zh-->
# 在模型内比较名字
<!--ja-->
# モデルの内部で名前を比較する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter writes the comparison of names as formulas of the first-order language of sets interpreted in the constructible universe: formulas that describe a name together with the set it denotes (`NameAt`{.Agda}), express that a name is least among the names of the same set (`LeastNameAt`{.Agda}) and compare two least names (`StepAt`{.Agda}). The formulas only describe the comparison; their adequacy is proved in a later chapter. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把名字的比较写成在可构造宇宙中解释的集合论一阶公式：描述名字及其所指称集合的公式 (`NameAt`{.Agda})，表达名字在同一集合的所有名字中最小的公式 (`LeastNameAt`{.Agda})，以及比较两个最小名字的公式 (`StepAt`{.Agda})。这些公式只描述比较，它们的充分性在后面的章节中证明。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、名前の比較を、構成可能宇宙で解釈される集合論の一階の論理式として書き下す。名前とそれが指示する集合を記述する論理式 (`NameAt`{.Agda})、名前が同じ集合を指示するすべての名前の中で最小であることを表す論理式 (`LeastNameAt`{.Agda})、二つの最小の名前を比較する論理式 (`StepAt`{.Agda}) である。これらの論理式は比較を記述するだけであり、その妥当性は後の章で証明される。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.NameComparison {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ↪-inj; member )
open import V.Constructions {ℓ} Ωr using ( ∅; ∅-empty; #_; ω; sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #mono; #-inj′; module VCode )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; Lset )
open import L.Ordinal {ℓ} Ωr using ( ∈#-elim; #∈#-elim )
open import L.Axioms.Basic {ℓ} Ωr using ( ∅ʟ; extensionalL )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Coding.Environment {ℓ} Ωr using ( env; lookup-spec )
open import L.Coding.Model {ℓ} Ωr using
  ( prAtL; prAtL-adequate; appAt; appAt-adequate; domAt; domAt-in; domAt-out
  ; domAt-intro; envOverAt )
open import L.Coding.Expressions {ℓ} Ωr using
  ( extAt; extAt-in-both; numL; sucAtL; sucAtL-adequate; consAtL )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.SatisfactionTable {ℓ} Ωr
  using ( slot; satTable; total; inSlot; entry-in )
open import L.Coding.SlotClosure {ℓ} Ωr using ( slotClosed )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( asConst )
open import L.Coding.CodeSet {ℓ} Ωr
  using ( keyS; AllCodes; AllCodes-out; key∈AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( keyBridge )
open import L.Coding.SatisfactionGraph {ℓ} Ωr using
  ( satGraphAt; GraphWitAt; graphAt-in; graphAt-out
  ; Bi; Ti; Ci; Ei; NN; ev; numν; numTags )
open import L.Coding.EnvironmentTower {ℓ} Ωr using ( towerAt; module Tower; module TowerHolds )
open import L.Coding.Quantification {ℓ} Ωr using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.PinnedRecursion {ℓ} Ωr using ( module SatSoundC; module SlotHolds )
open import L.Choice.CanonicalNames {ℓ} Ωr using ( module Naming; limitCode )
open import L.Choice.FiniteStageOrders {ℓ} Ωr using ( Limit; limitOrder )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat.Order
  using ( _<_; zero-≤; suc-≤-suc; pred-≤-pred; ¬-<-zero; <-trans )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = rec♯ ((u ≡ v) , trunc u v) (λ P d g → sep P d u v g) f t

  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)

  sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  sh4 i = suc (suc (suc (suc i)))

  sh5 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc n)))))
  sh5 i = suc (suc (suc (suc (suc i))))
```

```agda
private
  noAlpha : ⟪ ∅ ⟫ → ⊥₀
  noAlpha m = ∅-empty (⟪ ∅ ⟫↪ m) (member ∅ m)

  Fo∅ : ℕ → Type ℓ
  Fo∅ = Formula ⟪ ∅ ⟫

  ε : ⟪ ∅ ⟫ → ⊥* {ℓ}
  ε m = ⊥₀-rec (noAlpha m)

  sameCode : ∀ {n} (ψ : Fo∅ n) → mapFo ⟪ ∅ ⟫↪ ψ ≡ embed (mapFo ε ψ)
  sameCode ψ = cong (λ f → mapFo f ψ) (funExt (λ m → ⊥₀-rec (noAlpha m)))
             ∙ sym (mapFo-comp ε ⊥*-rec ψ)

  sameCode' : ∀ {n} (χ : Formula (⊥* {ℓ}) n)
            → mapFo ⟪ ∅ ⟫↪ (embed χ) ≡ embed χ
  sameCode' χ = mapFo-comp ⊥*-rec ⟪ ∅ ⟫↪ χ
              ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b))

  codeShift : {i j : ℕ} (e : i ≡ j) (ψ : Fo∅ i)
            → VCode.⌜ mapFo ⟪ ∅ ⟫↪ (subst Fo∅ e ψ) ⌝
            ≡ VCode.⌜ mapFo ⟪ ∅ ⟫↪ ψ ⌝
  codeShift e ψ = sym (constSubstCommSlice
    Fo∅ V♯ (λ _ u → VCode.⌜ mapFo ⟪ ∅ ⟫↪ u ⌝) e ψ)

freeCode-in : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
            → pr (# k) ((limitCode χ) .fst) ∈ᵗ (AllCodes ∅ʟ) .fst
freeCode-in k χ =
  subst (λ u → pr (# k) VCode.⌜ u ⌝ ∈ᵗ (AllCodes ∅ʟ) .fst) (sameCode' χ)
    (key∈AllCodes ∅ʟ (embed χ))

freeCode-out : (k : ℕ) (c : V♯) → pr (# k) c ∈ᵗ (AllCodes ∅ʟ) .fst
             → ∥ Σ[ χ ∶ Formula (⊥* {ℓ}) k ] (c ≡ (limitCode χ) .fst) ∥♯[ ℓ ]
freeCode-out k c h = map♯ read (AllCodes-out ∅ʟ (pr (# k) c , cL) h)
  where
  cL : ⟨ isL (pr (# k) c) ⟩
  cL = isL-trans h (AllCodes ∅ʟ .snd)

  read : Σ[ n ∶ ℕ ] Σ[ ψ ∶ Fo∅ n ] (pr (# k) c ≡ (keyS ∅ʟ ψ) .fst)
       → Σ[ χ ∶ Formula (⊥* {ℓ}) k ] (c ≡ (limitCode χ) .fst)
  read (n , (ψ , q)) = mapFo ε ψ' , (pr-inj q .snd ∙ step)
    where
    e : n ≡ k
    e = sym (#-inj′ (pr-inj q .fst))
    ψ' : Fo∅ k
    ψ' = subst Fo∅ e ψ
    step : VCode.⌜ mapFo ⟪ ∅ ⟫↪ ψ ⌝ ≡ VCode.⌜ embed (mapFo ε ψ') ⌝
    step = sym (codeShift e ψ) ∙ cong VCode.⌜_⌝ (sameCode ψ')
```

```agda
FreeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
FreeAt C₀ s a =
  ∃̇ ( sucAtL (suc a) zero
    ∧̇ ∃̇ ( prAtL zero (suc zero) (sh2 s)
         ∧̇ (var zero ∈̇ var (sh2 C₀)) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (C₀ s a : Fin n) (γ : Vec S n) (k : ℕ)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  FreeAt-in : pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst
            → ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
  FreeAt-in h = ∣ numAt , ( hsuc , ∣ keyAt , ( hpr , h ) ∣♯ ) ∣♯
    where
    numAt : S
    numAt = # (suc k) , numL (suc k)
    keyAt : S
    keyAt = pr (# (suc k)) ((lookup s γ) .fst) , isL-trans h (lookup C₀ γ .snd)
    hsuc : ⟨ (numAt ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
    hsuc = subst ⟨_⟩♯ (sym (sucAtL-adequate (suc a) zero (numAt ∷ γ)))
      (cong sucV (sym qa))
    hpr : ⟨ (keyAt ∷ numAt ∷ γ) ⊨ prAtL zero (suc zero) (sh2 s) ⟩♯
    hpr = subst ⟨_⟩♯
      (sym (prAtL-adequate zero (suc zero) (sh2 s) (keyAt ∷ numAt ∷ γ))) refl

  FreeAt-out : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
             → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst
  FreeAt-out = recΩ (pr (# (suc k)) ((lookup s γ) .fst) ∈ (lookup C₀ γ) .fst) atNum
    where
    Target : Type (ℓ-suc ℓ)
    Target = pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ (lookup C₀ γ) .fst

    atKey : (z : S) → z .fst ≡ sucV ((lookup a γ) .fst)
          → Σ[ y ∶ S ] ( ⟨ (y ∷ z ∷ γ) ⊨ prAtL zero (suc zero) (sh2 s) ⟩♯
                       × y .fst ∈ᵗ (lookup C₀ γ) .fst )
          → Target
    atKey z qz (y , (hp , hy)) =
      subst (λ u → u ∈ᵗ (lookup C₀ γ) .fst)
        (subst ⟨_⟩♯ (prAtL-adequate zero (suc zero) (sh2 s) (y ∷ z ∷ γ)) hp
         ∙ cong (λ u → pr u ((lookup s γ) .fst)) (qz ∙ cong sucV qa)) hy

    atNum : Σ[ z ∶ S ] ( ⟨ (z ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
                       × ⟨ (z ∷ γ) ⊨ ∃̇ ( prAtL zero (suc zero) (sh2 s)
                                       ∧̇ (var zero ∈̇ var (sh2 C₀)) ) ⟩♯ )
          → Target
    atNum (z , (hs , hk)) = recΩ (pr (# (suc k)) ((lookup s γ) .fst)
                                         ∈ (lookup C₀ γ) .fst)
      (atKey z (subst ⟨_⟩♯ (sucAtL-adequate (suc a) zero (z ∷ γ)) hs)) hk
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (C₀ s a : Fin n) (γ : Vec S n) (k : ℕ)
         (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  codeFree-out : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
               → ∥ Σ[ χ ∶ Formula (⊥* {ℓ}) (suc k) ]
                     ((lookup s γ) .fst ≡ (limitCode χ) .fst) ∥♯[ ℓ ]
  codeFree-out h = freeCode-out (suc k) ((lookup s γ) .fst)
    (subst (λ u → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ u) q₀
      (FreeAt-out C₀ s a γ k qa h))

  codeFree-in : (χ : Formula (⊥* {ℓ}) (suc k))
              → (lookup s γ) .fst ≡ (limitCode χ) .fst → ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
  codeFree-in χ q = FreeAt-in C₀ s a γ k qa
    (subst (λ u → pr (# (suc k)) ((lookup s γ) .fst) ∈ᵗ u) (sym q₀)
      (subst (λ u → pr (# (suc k)) u ∈ᵗ (AllCodes ∅ʟ) .fst) (sym q)
        (freeCode-in (suc k) χ)))
```

</div>
</details>

```agda
private
  memberOf : (k : ℕ) (g : Fin k → V♯) (x y : V♯) → pr x y ∈ᵗ env g
           → ∥ Σ[ i ∶ Fin k ] ((x ≡ # (toℕ i)) × (y ≡ g i)) ∥♯[ ℓ ]
  memberOf k g x y = map♯
    (λ { (li , e) → lower li
       , (sym (pr-inj e .fst) , sym (pr-inj e .snd)) })

  entryOf : (k : ℕ) (g : Fin k → V♯) (i : Fin k)
          → pr (# (toℕ i)) (g i) ∈ᵗ env g
  entryOf k g i = ∣ lift i , refl ∣♯

  dom-into : (k : ℕ) (g : Fin k → V♯) (x : V♯)
           → ∥ Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) ∥♯[ ℓ ] → x ∈ᵗ # k
  dom-into k g x = recΩ (x ∈ # k) atEntry
    where
    atIndex : (u : V♯) → Σ[ i ∶ Fin k ] ((x ≡ # (toℕ i)) × (u ≡ g i))
            → x ∈ᵗ # k
    atIndex u (i , (qx , _)) = subst (λ v → v ∈ᵗ # k) (sym qx)
      (#mono (toℕ i) k (toℕ<n i))
    atEntry : Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) → x ∈ᵗ # k
    atEntry (y , p) = recΩ (x ∈ # k) (atIndex (y .fst))
      (memberOf k g x (y .fst) p)

  dom-from : (k : ℕ) (g : Fin k → V♯) → ((i : Fin k) → ⟨ isL (g i) ⟩)
           → (x : V♯) → x ∈ᵗ # k → ∥ Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g) ∥♯[ ℓ ]
  dom-from k g cg x h = map♯ atNumeral (∈#-elim k x h)
    where
    atNumeral : Σ[ m ∶ ℕ ] ((m < k) × (x ≡ # m))
              → Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ env g)
    atNumeral (m , (p , qx)) = (g i , cg i)
      , subst (λ u → pr u (g i) ∈ᵗ env g) (sym qi) (entryOf k g i)
      where
      i : Fin k
      i = fromℕ' k m p
      qi : x ≡ # (toℕ i)
      qi = qx ∙ cong #_ (sym (toFromId' k m p))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e d : Fin n) (γ : Vec S n)
         (k : ℕ) (g : Fin k → V♯) (cg : (i : Fin k) → ⟨ isL (g i) ⟩)
         (qe : (lookup e γ) .fst ≡ env g) where
```
</summary>
<div class="submodule-fold-content">

```agda
  domAt-numeral : ⟨ γ ⊨ domAt e d ⟩♯ → (lookup d γ) .fst ≡ # k
  domAt-numeral h = cong (λ p → p .fst) (extensionalL {a = lookup d γ} {b = # k , numL k} pt)
    where
    fwd : (x : S) → x .fst ∈ᵗ (lookup d γ) .fst → x .fst ∈ᵗ # k
    fwd x hx = dom-into k g (x .fst)
      (subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) qe
        (domAt-in e d γ h x hx))
    bwd : (x : S) → x .fst ∈ᵗ # k → x .fst ∈ᵗ (lookup d γ) .fst
    bwd x hx = recΩ (x .fst ∈ (lookup d γ) .fst) put (dom-from k g cg (x .fst) hx)
      where
      put : Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ env g) → x .fst ∈ᵗ (lookup d γ) .fst
      put (y , p) = domAt-out e d γ h x y
        (subst (λ u → pr (x .fst) (y .fst) ∈ᵗ u) (sym qe) p)
    pt : (x : S) → (x ∈ˢ lookup d γ) ≡ (x ∈ˢ (# k , numL k))
    pt x = hProp♯≡ (fwd x) (bwd x)

  domAt-fill : (lookup d γ) .fst ≡ # k → ⟨ γ ⊨ domAt e d ⟩♯
  domAt-fill qd = domAt-intro e d γ step
    where
    step : (x : S)
         → (∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup e γ) .fst) ∥♯[ ℓ ]
            → x .fst ∈ᵗ (lookup d γ) .fst)
         × (x .fst ∈ᵗ (lookup d γ) .fst
            → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup e γ) .fst) ∥♯[ ℓ ])
    step x =
        (λ hy → subst (λ u → x .fst ∈ᵗ u) (sym qd) (dom-into k g (x .fst)
          (subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) qe hy)))
      , (λ hx → subst (λ u → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ u) ∥♯[ ℓ ]) (sym qe)
          (dom-from k g cg (x .fst) (subst (λ u → x .fst ∈ᵗ u) qd hx)))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Bs : S
    Bs = lookup B γ

    fr : ∀ {m} (φ : Formula S m) → Vec S (14 + n)
    fr φ = ev numν (Tower.tower Bs) (slot Bs φ) (satTable Bs φ) Bs γ

    tgs : ∀ {m} (φ : Formula S m) → Tags (fr φ) NN
    tgs φ = numTags (Tower.tower Bs) (slot Bs φ) (satTable Bs φ) Bs γ

    htow : ∀ {m} (φ : Formula S m) → ⟨ fr φ ⊨ towerAt Ei Bi (NN f0) ⟩♯
    htow φ = TowerHolds.holds Ei Bi (NN f0) (fr φ) Bs refl refl refl

    hdom : ∀ {m} (φ : Formula S m) → ⟨ fr φ ⊨ domAt Ti Ci ⟩♯
    hdom φ = domAt-intro Ti Ci (fr φ)
      (λ z → (λ h → recΩ (z .fst ∈ (slot Bs φ) .fst)
                 (λ { (w , hw) → inSlot Bs φ (z .fst) (w .fst) hw }) h)
           , (λ h → total Bs φ (z .fst) h))

  graphAt-value : ∀ {m} (ψ : Formula ⟪ Bs .fst ⟫ m)
                → (lookup x γ) .fst ≡ (keyS Bs ψ) .fst
                → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
                → ⟨ γ ⊨ satGraphAt B x y ⟩♯
  graphAt-value {m} ψ qx qy = graphAt-in B x y γ
    ∣ numν
    , (Tower.tower Bs
    , (slot Bs φ
    , (satTable Bs φ
    , (Bs
    , (refl
    , (tgs φ
    , (htow φ
    , (slotClosed Bs φ (Tower.tower Bs ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
         ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ γ)
    , (hdom φ
    , (subst2 (λ u v → pr u v ∈ᵗ (satTable Bs φ) .fst)
         (sym (qx ∙ keyBridge Bs ψ)) (sym qy) (entry-in Bs φ)
    , SlotHolds.holds Bs Ti Bi Ci Ei NN (fr φ) refl (tgs φ) (htow φ) ψ refl refl)))))))))) ∣♯
    where
    φ : Formula S m
    φ = mapFo (asConst Bs) ψ

  graphAt-only : ∀ {m} (ψ : Formula ⟪ Bs .fst ⟫ m)
               → (lookup x γ) .fst ≡ (keyS Bs ψ) .fst
               → ⟨ γ ⊨ satGraphAt B x y ⟩♯
               → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
  graphAt-only {m} ψ qx h =
    recP ((lookup y γ) .fst) ((Sat Bs (mapFo (asConst Bs) ψ)) .fst) read (graphAt-out B x y γ h)
    where
    read : GraphWitAt B x y γ → (lookup y γ) .fst ≡ (Sat Bs (mapFo (asConst Bs) ψ)) .fst
    read (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) =
      SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b γ) Bs eb tg hE hc h12
        ψ (subst (λ u → u ∈ᵗ C .fst) qx
             (domAt-out Ti Ci (ev ν E C T b γ) hd (lookup x γ) (lookup y γ) ha))
        (lookup y γ)
        (subst (λ u → pr u ((lookup y γ) .fst) ∈ᵗ T .fst) qx ha)
```

</div>
</details>

```agda
DenoteBody : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S (suc n)
DenoteBody B C s e =
  (var zero ∈̇ var (suc B))
  ∧̇ ∃̇ ( consAtL zero (suc zero) (sh2 e)
       ∧̇ ∃̇ ( domAt (suc zero) zero
            ∧̇ ∃̇ ( (var zero ∈̇ var (sh4 C))
                 ∧̇ ( prAtL zero (suc zero) (sh4 s)
                   ∧̇ ∃̇ ( satGraphAt (sh5 B) (suc zero) zero
                        ∧̇ (var (suc (suc (suc zero))) ∈̇ var zero) ) ) ) ) )

NameAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
       → Formula S n
NameAt B C C₀ s a e d =
  FreeAt C₀ s a
  ∧̇ ( (var a ∈̇ con ωʟ)
    ∧̇ ( envOverAt e a B ∧̇ extAt d (DenoteBody B C s e) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B C s e : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  DenoteOf : (z : S) → Type (ℓ-suc ℓ)
  DenoteOf z = Σ[ c ∶ S ] Σ[ k ∶ S ] Σ[ key ∶ S ] Σ[ v ∶ S ]
    ( ⟨ (c ∷ z ∷ γ) ⊨ consAtL zero (suc zero) (sh2 e) ⟩♯
    × ( ⟨ (k ∷ c ∷ z ∷ γ) ⊨ domAt (suc zero) zero ⟩♯
      × ( key .fst ∈ᵗ (lookup C γ) .fst
        × ( (key .fst ≡ pr (k .fst) ((lookup s γ) .fst))
          × ( ⟨ (v ∷ key ∷ k ∷ c ∷ z ∷ γ) ⊨ satGraphAt (sh5 B) (suc zero) zero ⟩♯
            × c .fst ∈ᵗ v .fst ) ) ) ) )

  DenoteBody-in : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf z
                → ⟨ (z ∷ γ) ⊨ DenoteBody B C s e ⟩♯
  DenoteBody-in z hz (c , (k , (key , (v , (hc , (hk , (hi , (hp , (hg , hm)))))))))
    = hz , ∣ c , (hc , ∣ k , (hk , ∣ key , (hi
    , ( subst ⟨_⟩♯ (sym (prAtL-adequate zero (suc zero) (sh4 s) (key ∷ k ∷ c ∷ z ∷ γ))) hp
      , ∣ v , (hg , hm) ∣♯ )) ∣♯) ∣♯) ∣♯

  DenoteBody-out : (z : S) → ⟨ (z ∷ γ) ⊨ DenoteBody B C s e ⟩♯
                 → z .fst ∈ᵗ (lookup B γ) .fst × ∥ DenoteOf z ∥♯[ ℓ ]
  DenoteBody-out z (hz , hc) = hz , bind♯ hc
    (λ { (c , (hc , hk)) → bind♯ hk
      (λ { (k , (hk , hkey)) → bind♯ hkey
        (λ { (key , (hi , (hp , hv))) → map♯
          (λ { (v , (hg , hm)) → c , (k , (key , (v , (hc , (hk , (hi
            , ( subst ⟨_⟩♯
                  (prAtL-adequate zero (suc zero) (sh4 s) (key ∷ k ∷ c ∷ z ∷ γ)) hp
              , (hg , hm) ))))))) }) hv }) }) })
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (B C C₀ s a e d : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  NameAt-in : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
            → (lookup a γ) .fst ∈ᵗ ω
            → ⟨ γ ⊨ envOverAt e a B ⟩♯
            → ((z : S) → z .fst ∈ᵗ (lookup d γ) .fst
               → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z)
            → ((z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf B C s e γ z
               → z .fst ∈ᵗ (lookup d γ) .fst)
            → ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯
  NameAt-in hf ha he into back =
    hf , (ha , (he , extAt-in-both d (DenoteBody B C s e) γ
      (λ z hz → DenoteBody-in B C s e γ z (into z hz .fst) (into z hz .snd))
      (λ z h → recΩ (z .fst ∈ (lookup d γ) .fst)
                 (back z (DenoteBody-out B C s e γ z h .fst))
                 (DenoteBody-out B C s e γ z h .snd))))
```

</div>
</details>

```agda
private
  sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  sh3 i = suc (suc (suc i))

  sh6 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc (suc n))))))
  sh6 i = suc (suc (suc (suc (suc (suc i)))))

LexAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
LexAt P a e₁ e₂ =
  ∃̇∈ (var a) (
    ∃̇ ( ∃̇ ( appAt (sh3 e₁) (suc (suc zero)) (suc zero)
           ∧̇ ( appAt (sh3 e₂) (suc (suc zero)) zero
             ∧̇ ( appAt (sh3 P) (suc zero) zero
               ∧̇ ∀̇∈ (var (suc (suc zero))) (
                    ∃̇ ( appAt (sh5 e₁) (suc zero) zero
                      ∧̇ appAt (sh5 e₂) (suc zero) zero ) ) ) ) ) ) )

≺At : ∀ {n} → Fin n → Fin n
    → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
≺At R P s₁ a₁ e₁ s₂ a₂ e₂ =
      appAt R s₁ s₂
  ∨̇ ( (var s₂ ≐ var s₁)
    ∧̇ ( (var a₁ ∈̇ var a₂)
      ∨̇ ( (var a₂ ≐ var a₁) ∧̇ LexAt P a₁ e₁ e₂ ) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (P a e₁ e₂ : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Body : Formula S (suc (suc (suc (suc (suc n)))))
    Body = appAt (sh5 e₁) (suc zero) zero ∧̇ appAt (sh5 e₂) (suc zero) zero

    Inner : (i u v : S) → Type (ℓ-suc ℓ)
    Inner i u v =
      ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 e₁) (suc (suc zero)) (suc zero) ⟩♯
      × ( ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 e₂) (suc (suc zero)) zero ⟩♯
        × ( ⟨ (v ∷ u ∷ i ∷ γ) ⊨ appAt (sh3 P) (suc zero) zero ⟩♯
          × ((j : S) → j .fst ∈ᵗ i .fst
             → ∥ Σ[ x ∶ S ] ⟨ (x ∷ j ∷ v ∷ u ∷ i ∷ γ) ⊨ Body ⟩♯ ∥♯[ ℓ ]) ) )

  Agrees : (i : S) → Type (ℓ-suc ℓ)
  Agrees i = (j : S) → j .fst ∈ᵗ i .fst
           → ∥ Σ[ x ∶ S ] ( pr (j .fst) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                          × pr (j .fst) (x .fst) ∈ᵗ (lookup e₂ γ) .fst ) ∥♯[ ℓ ]

  Differs : Type (ℓ-suc ℓ)
  Differs = Σ[ i ∶ S ] Σ[ u ∶ S ] Σ[ v ∶ S ]
    ( i .fst ∈ᵗ (lookup a γ) .fst
    × ( pr (i .fst) (u .fst) ∈ᵗ (lookup e₁ γ) .fst
      × ( pr (i .fst) (v .fst) ∈ᵗ (lookup e₂ γ) .fst
        × ( pr (u .fst) (v .fst) ∈ᵗ (lookup P γ) .fst × Agrees i ) ) ) )

  private
    pack : (i u v : S) → Inner i u v → Agrees i
    pack i u v (_ , (_ , (_ , hj))) j hj' = map♯
      (λ { (x , (p₁ , p₂)) → x
         , ( subst ⟨_⟩♯
               (appAt-adequate (sh5 e₁) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ)) p₁
           , subst ⟨_⟩♯
               (appAt-adequate (sh5 e₂) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ)) p₂ ) })
      (hj j hj')

    unpack : (i u v : S) → Agrees i
           → (j : S) → j .fst ∈ᵗ i .fst
           → ∥ Σ[ x ∶ S ] ⟨ (x ∷ j ∷ v ∷ u ∷ i ∷ γ) ⊨ Body ⟩♯ ∥♯[ ℓ ]
    unpack i u v hj j hj' = map♯
      (λ { (x , (p₁ , p₂)) → x
         , ( subst ⟨_⟩♯
               (sym (appAt-adequate (sh5 e₁) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ))) p₁
           , subst ⟨_⟩♯
               (sym (appAt-adequate (sh5 e₂) (suc zero) zero (x ∷ j ∷ v ∷ u ∷ i ∷ γ))) p₂ ) })
      (hj j hj')

  LexAt-in : Differs → ⟨ γ ⊨ LexAt P a e₁ e₂ ⟩♯
  LexAt-in (i , (u , (v , (hi , (h₁ , (h₂ , (hp , hj)))))))
    = ∣ i , (hi , ∣ u , ∣ v
    , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 e₁) (suc (suc zero)) (suc zero) γ₃)) h₁
      , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 e₂) (suc (suc zero)) zero γ₃)) h₂
        , ( subst ⟨_⟩♯ (sym (appAt-adequate (sh3 P) (suc zero) zero γ₃)) hp
          , unpack i u v hj ) ) ) ∣♯ ∣♯) ∣♯
    where
    γ₃ : Vec S (suc (suc (suc n)))
    γ₃ = v ∷ u ∷ i ∷ γ

  LexAt-out : ⟨ γ ⊨ LexAt P a e₁ e₂ ⟩♯ → ∥ Differs ∥♯[ ℓ ]
  LexAt-out h = bind♯ h atIndex
    where
    atValue : (i u v : S) → i .fst ∈ᵗ (lookup a γ) .fst → Inner i u v → Differs
    atValue i u v hi h@(h₁ , (h₂ , (hp , _))) = i , (u , (v
      , ( hi
        , ( subst ⟨_⟩♯
              (appAt-adequate (sh3 e₁) (suc (suc zero)) (suc zero) (v ∷ u ∷ i ∷ γ)) h₁
          , ( subst ⟨_⟩♯
                (appAt-adequate (sh3 e₂) (suc (suc zero)) zero (v ∷ u ∷ i ∷ γ)) h₂
            , ( subst ⟨_⟩♯
                  (appAt-adequate (sh3 P) (suc zero) zero (v ∷ u ∷ i ∷ γ)) hp
              , pack i u v h ) ) ) ) ))

    atSecond : (i u : S) → i .fst ∈ᵗ (lookup a γ) .fst
             → Σ[ v ∶ S ] Inner i u v → ∥ Differs ∥♯[ ℓ ]
    atSecond i u hi (v , h) = ∣ atValue i u v hi h ∣♯

    atFirst : (i : S) → i .fst ∈ᵗ (lookup a γ) .fst
            → Σ[ u ∶ S ] ∥ Σ[ v ∶ S ] Inner i u v ∥♯[ ℓ ] → ∥ Differs ∥♯[ ℓ ]
    atFirst i hi (u , h) = bind♯ h (atSecond i u hi)

    atIndex : Σ[ i ∶ S ] ( i .fst ∈ᵗ (lookup a γ) .fst
                         × ∥ Σ[ u ∶ S ] ∥ Σ[ v ∶ S ] Inner i u v ∥♯[ ℓ ] ∥♯[ ℓ ] )
            → ∥ Differs ∥♯[ ℓ ]
    atIndex (i , (hi , h)) = bind♯ h (atFirst i hi)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (R P s₁ a₁ e₁ s₂ a₂ e₂ : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Below : Type (ℓ-suc ℓ)
  Below = (pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ (lookup R γ) .fst)
        ⊎ ( ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
          × ( ((lookup a₁ γ) .fst ∈ᵗ (lookup a₂ γ) .fst)
            ⊎ ( ((lookup a₂ γ) .fst ≡ (lookup a₁ γ) .fst)
              × Differs P a₁ e₁ e₂ γ ) ) )

  ≺At-in : Below → ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯
  ≺At-in (inl h) =
    ∣ inl (subst ⟨_⟩♯ (sym (appAt-adequate R s₁ s₂ γ)) h) ∣♯
  ≺At-in (inr (q , inl h)) = ∣ inr (q , ∣ inl h ∣♯) ∣♯
  ≺At-in (inr (q , inr (q' , h))) =
    ∣ inr (q , ∣ inr (q' , LexAt-in P a₁ e₁ e₂ γ h) ∣♯) ∣♯

  ≺At-out : ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯ → ∥ Below ∥♯[ ℓ ]
  ≺At-out h = bind♯ h outer
    where
    inner : ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
          → ((lookup a₁ γ) .fst ∈ᵗ (lookup a₂ γ) .fst)
          ⊎ ( ((lookup a₂ γ) .fst ≡ (lookup a₁ γ) .fst)
            × ⟨ γ ⊨ LexAt P a₁ e₁ e₂ ⟩♯ )
          → ∥ Below ∥♯[ ℓ ]
    inner q (inl h) = ∣ inr (q , inl h) ∣♯
    inner q (inr (q' , h)) =
      map♯ (λ u → inr (q , inr (q' , u))) (LexAt-out P a₁ e₁ e₂ γ h)

    outer : ⟨ γ ⊨ appAt R s₁ s₂ ⟩♯
          ⊎ ( ((lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst)
            × ⟨ γ ⊨ ( (var a₁ ∈̇ var a₂)
                    ∨̇ ( (var a₂ ≐ var a₁) ∧̇ LexAt P a₁ e₁ e₂ ) ) ⟩♯ )
          → ∥ Below ∥♯[ ℓ ]
    outer (inl h) = ∣ inl (subst ⟨_⟩♯ (appAt-adequate R s₁ s₂ γ) h) ∣♯
    outer (inr (q , h)) = bind♯ h (inner q)
```

</div>
</details>

```agda
private
  s6a a6a e6a s6b a6b e6b : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  s6a = suc (suc (suc (suc (suc zero))))
  a6a = suc (suc (suc (suc zero)))
  e6a = suc (suc (suc zero))
  s6b = suc (suc zero)
  a6b = suc zero
  e6b = zero

LeastNameAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n
            → Fin n → Fin n → Fin n → Fin n → Formula S n
LeastNameAt R P B C C₀ s a e d =
  NameAt B C C₀ s a e d
  ∧̇ ∀̇ (∀̇ (∀̇ ( NameAt (sh3 B) (sh3 C) (sh3 C₀)
                      (suc (suc zero)) (suc zero) zero (sh3 d)
             ⇒̇ ¬̇ (≺At (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
                        (sh3 s) (sh3 a) (sh3 e)) )))

private
  exists-map : {A : Type (ℓ-suc ℓ)} {B C : A → Type (ℓ-suc ℓ)}
             → ((x : A) → B x → ∥ C x ∥♯[ ℓ ])
             → ∥ Σ A B ∥♯[ ℓ ] → ∥ Σ A C ∥♯[ ℓ ]
  exists-map f t = bind♯ t (λ { (x , h) → map♯ (x ,_) (f x h) })

∃₆ : ∀ {n} → Formula S (suc (suc (suc (suc (suc (suc n)))))) → Formula S n
∃₆ φ = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ φ)))))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (φ : Formula S (suc (suc (suc (suc (suc (suc n))))))) (γ : Vec S n)
         where
```
</summary>
<div class="submodule-fold-content">

```agda
  Six : Type (ℓ-suc ℓ)
  Six = Σ[ s₁ ∶ S ] Σ[ k₁ ∶ S ] Σ[ p₁ ∶ S ] Σ[ s₂ ∶ S ] Σ[ k₂ ∶ S ] Σ[ p₂ ∶ S ]
          ⟨ (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) ⊨ φ ⟩♯

  ∃₆-in : Six → ⟨ γ ⊨ ∃₆ φ ⟩♯
  ∃₆-in (s₁ , (k₁ , (p₁ , (s₂ , (k₂ , (p₂ , h)))))) =
    ∣ s₁ , ∣ k₁ , ∣ p₁ , ∣ s₂ , ∣ k₂ , ∣ p₂ , h ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯

  ∃₆-out : ⟨ γ ⊨ ∃₆ φ ⟩♯ → ∥ Six ∥♯[ ℓ ]
  ∃₆-out = exists-map (λ s₁ →
    exists-map (λ k₁ →
      exists-map (λ p₁ →
        exists-map (λ s₂ →
          exists-map (λ k₂ → map♯ (λ p → p))))))
```

</div>
</details>

```agda
StepBody : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
         → Formula S (suc (suc (suc (suc (suc (suc n))))))
StepBody R P B C C₀ x y =
    LeastNameAt (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀) s6a a6a e6a (sh6 x)
  ∧̇ ( LeastNameAt (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀) s6b a6b e6b (sh6 y)
    ∧̇ ≺At (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b )

StepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n
       → Formula S n
StepAt R P B C C₀ x y = ∃₆ (StepBody R P B C C₀ x y)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (R P B C C₀ x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  StepOf : Type (ℓ-suc ℓ)
  StepOf = Six (StepBody R P B C C₀ x y) γ

  StepAt-in : StepOf → ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
  StepAt-in = ∃₆-in (StepBody R P B C C₀ x y) γ

  StepAt-out : ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯ → ∥ StepOf ∥♯[ ℓ ]
  StepAt-out = ∃₆-out (StepBody R P B C C₀ x y) γ
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Adequacy (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module NM = Naming A w

  open NM using ( Name; arity; params; codeOf; _≺ᵥ_; _≺ₙ_ )
  open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )

  Lex : ∀ {k} → Vec ⟪ A ⟫ k → Vec ⟪ A ⟫ k → Type (ℓ-suc ℓ)
  Lex {k} p q = Σ[ i ∶ Fin k ]
    ( (lookup i p ≺ₚ lookup i q)
    × ((j : Fin k) → toℕ j < toℕ i → lookup j p ≡ lookup j q) )

  lex-vec : ∀ {k} (p q : Vec ⟪ A ⟫ k) → Lex p q → p ≺ᵥ q
  lex-vec (x ∷ p) (y ∷ q) (zero  , (h , _)) = inl h
  lex-vec (x ∷ p) (y ∷ q) (suc i , (h , ag)) =
    inr (ag zero (suc-≤-suc zero-≤) , lex-vec p q (i , (h , λ j hj → ag (suc j) (suc-≤-suc hj))))

  vec-lex : ∀ {k} (p q : Vec ⟪ A ⟫ k) → p ≺ᵥ q → Lex p q
  vec-lex []      []      h = ⊥*-rec h
  vec-lex (x ∷ p) (y ∷ q) (inl h) = zero , (h , λ j hj → ⊥₀-rec (¬-<-zero hj))
  vec-lex (x ∷ p) (y ∷ q) (inr (e , h)) = suc (vec-lex p q h .fst)
    , ( vec-lex p q h .snd .fst
      , step )
    where
    step : (j : Fin (suc _)) → toℕ j < suc (toℕ (vec-lex p q h .fst))
         → lookup j (x ∷ p) ≡ lookup j (y ∷ q)
    step zero    _  = e
    step (suc j) hj = vec-lex p q h .snd .snd j (pred-≤-pred hj)
```

```agda
  open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )

  ix : ⟪ A ⟫ → V♯
  ix m = ⟪ A ⟫↪ m

  ixL : ⟪ A ⟫ → S
  ixL m = ix m , isL-trans (member A m) pA

  pfam : (t : Name) → Fin (arity t) → V♯
  pfam t i = ix (lookup i (params t))

  ix-inj : (u v : ⟪ A ⟫) → ix u ≡ ix v → u ≡ v
  ix-inj u v = ↪-inj {v = A}
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Keys (Rs Ps : S)
              (Rrep : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ Rs .fst → u ≺ˡ v)
              (Rfill : (u v : Limit) → u ≺ˡ v → pr (u .fst) (v .fst) ∈ᵗ Rs .fst)
              (Prep : (u v : ⟪ A ⟫) → pr (ix u) (ix v) ∈ᵗ Ps .fst → u ≺ₚ v)
              (Pfill : (u v : ⟪ A ⟫) → u ≺ₚ v → pr (ix u) (ix v) ∈ᵗ Ps .fst)
              where
```
</summary>
<div class="submodule-fold-content">

```agda
    module _ {n : ℕ} (P a₁ e₁ e₂ : Fin n) (γ : Vec S n) (t₁ t₂ : Name)
             (qP : (lookup P γ) .fst ≡ Ps .fst)
             (qa : (lookup a₁ γ) .fst ≡ # (arity t₁))
             (qk : arity t₂ ≡ arity t₁)
             (q₁ : (lookup e₁ γ) .fst ≡ env (pfam t₁))
             (q₂ : (lookup e₂ γ) .fst
                 ≡ env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) qk (params t₂)))))
             where
      private
        pr₁ : Fin (arity t₁) → ⟪ A ⟫
        pr₁ i = lookup i (params t₁)

        pr₂ : Fin (arity t₁) → ⟪ A ⟫
        pr₂ i = lookup i (subst (Vec ⟪ A ⟫) qk (params t₂))

        at₁ : (i : Fin (arity t₁)) (u : S)
            → pr (# (toℕ i)) (u .fst) ∈ᵗ (lookup e₁ γ) .fst → u .fst ≡ ix (pr₁ i)
        at₁ i u h = subst ⟨_⟩♯ (lookup-spec (pfam t₁) i (u .fst))
          (subst (λ z → pr (# (toℕ i)) (u .fst) ∈ᵗ z) q₁ h)

        at₂ : (i : Fin (arity t₁)) (u : S)
            → pr (# (toℕ i)) (u .fst) ∈ᵗ (lookup e₂ γ) .fst → u .fst ≡ ix (pr₂ i)
        at₂ i u h = subst ⟨_⟩♯ (lookup-spec (λ j → ix (pr₂ j)) i (u .fst))
          (subst (λ z → pr (# (toℕ i)) (u .fst) ∈ᵗ z) q₂ h)

        put₁ : (i : Fin (arity t₁))
             → pr (# (toℕ i)) (ix (pr₁ i)) ∈ᵗ (lookup e₁ γ) .fst
        put₁ i = subst (λ z → pr (# (toℕ i)) (ix (pr₁ i)) ∈ᵗ z) (sym q₁)
          (subst ⟨_⟩♯ (sym (lookup-spec (pfam t₁) i (ix (pr₁ i)))) refl)

        put₂ : (i : Fin (arity t₁))
             → pr (# (toℕ i)) (ix (pr₂ i)) ∈ᵗ (lookup e₂ γ) .fst
        put₂ i = subst (λ z → pr (# (toℕ i)) (ix (pr₂ i)) ∈ᵗ z) (sym q₂)
          (subst ⟨_⟩♯ (sym (lookup-spec (λ j → ix (pr₂ j)) i (ix (pr₂ i)))) refl)

        numAt : (m : ℕ) → S
        numAt m = # m , numL m

      lex-fill : Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂))
               → Differs P a₁ e₁ e₂ γ
      lex-fill (i , (hlt , agree)) = numAt (toℕ i)
        , ( ixL (pr₁ i) , ( ixL (pr₂ i)
        , ( subst (λ z → # (toℕ i) ∈ᵗ z) (sym qa)
              (#mono (toℕ i) (arity t₁) (toℕ<n i))
          , ( put₁ i
            , ( put₂ i
              , ( subst (λ z → pr (ix (pr₁ i)) (ix (pr₂ i)) ∈ᵗ z) (sym qP)
                    (Pfill (pr₁ i) (pr₂ i) hlt)
                , agrees ) ) ) ) ) )
        where
        agrees : Agrees P a₁ e₁ e₂ γ (numAt (toℕ i))
        agrees j hj = map♯ step (∈#-elim (toℕ i) (j .fst) hj)
          where
          step : Σ[ m ∶ ℕ ] ((m < toℕ i) × (j .fst ≡ # m))
               → Σ[ x ∶ S ] ( pr (j .fst) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                            × pr (j .fst) (x .fst) ∈ᵗ (lookup e₂ γ) .fst )
          step (m , (hm , qj)) = ixL (pr₁ jx)
            , ( subst (λ z → pr z (ix (pr₁ jx)) ∈ᵗ (lookup e₁ γ) .fst)
                  (sym qjx) (put₁ jx)
              , subst (λ z → pr z (ix (pr₁ jx)) ∈ᵗ (lookup e₂ γ) .fst) (sym qjx)
                  (subst (λ y → pr (# (toℕ jx)) (ix y) ∈ᵗ (lookup e₂ γ) .fst)
                    (sym (agree jx (subst (_< toℕ i) (sym qm) hm))) (put₂ jx)) )
            where
            jx : Fin (arity t₁)
            jx = fromℕ' (arity t₁) m (<-trans hm (toℕ<n i))
            qm : toℕ jx ≡ m
            qm = toFromId' (arity t₁) m (<-trans hm (toℕ<n i))
            qjx : j .fst ≡ # (toℕ jx)
            qjx = qj ∙ cong #_ (sym qm)

      lex-read : Differs P a₁ e₁ e₂ γ
               → ∥ Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂)) ∥♯[ ℓ ]
      lex-read (i , (u , (v , (hi , (h₁ , (h₂ , (hp , ag))))))) =
        map♯ atIndex (∈#-elim (arity t₁) (i .fst)
          (subst (λ z → i .fst ∈ᵗ z) qa hi))
        where
        atIndex : Σ[ m ∶ ℕ ] ((m < arity t₁) × (i .fst ≡ # m))
                → Lex (params t₁) (subst (Vec ⟪ A ⟫) qk (params t₂))
        atIndex (m , (hm , qi)) = ι , (below , agrees)
          where
          ι : Fin (arity t₁)
          ι = fromℕ' (arity t₁) m hm
          qι : i .fst ≡ # (toℕ ι)
          qι = qi ∙ cong #_ (sym (toFromId' (arity t₁) m hm))
          qu : u .fst ≡ ix (pr₁ ι)
          qu = at₁ ι u (subst (λ z → pr z (u .fst) ∈ᵗ (lookup e₁ γ) .fst) qι h₁)
          qv : v .fst ≡ ix (pr₂ ι)
          qv = at₂ ι v (subst (λ z → pr z (v .fst) ∈ᵗ (lookup e₂ γ) .fst) qι h₂)
          below : pr₁ ι ≺ₚ pr₂ ι
          below = Prep (pr₁ ι) (pr₂ ι)
            (subst2 (λ y z → pr y z ∈ᵗ Ps .fst) qu qv
              (subst (λ z → pr (u .fst) (v .fst) ∈ᵗ z) qP hp))
          agrees : (j : Fin (arity t₁)) → toℕ j < toℕ ι → pr₁ j ≡ pr₂ j
          agrees j hj = ix-inj (pr₁ j) (pr₂ j)
            (recP (ix (pr₁ j)) (ix (pr₂ j)) same
              (ag (numAt (toℕ j))
                (subst (λ z → # (toℕ j) ∈ᵗ z) (sym qι) (#mono (toℕ j) (toℕ ι) hj))))
            where
            same : Σ[ x ∶ S ] ( pr (# (toℕ j)) (x .fst) ∈ᵗ (lookup e₁ γ) .fst
                              × pr (# (toℕ j)) (x .fst) ∈ᵗ (lookup e₂ γ) .fst )
                 → ix (pr₁ j) ≡ ix (pr₂ j)
            same (x , (k₁ , k₂)) = sym (at₁ j x k₁) ∙ at₂ j x k₂
```

```agda
    private
      envShift : (t : Name) {k : ℕ} (e : arity t ≡ k)
               → env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) e (params t))))
               ≡ env (pfam t)
      envShift t e = sym (constSubstCommSlice
        (Vec ⟪ A ⟫) V♯ (λ _ v → env (λ i → ix (lookup i v))) e (params t))

      vecShift : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ k) (q : Vec ⟪ A ⟫ i)
               → (p ≺ᵥ subst (Vec ⟪ A ⟫) e q) ≡ (p ≺ᵥ q)
      vecShift e p q = sym (constSubstCommSlice
        (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → p ≺ᵥ v) e q)

    module _ {n : ℕ} (R P s₁ a₁ e₁ s₂ a₂ e₂ : Fin n) (γ : Vec S n) (t₁ t₂ : Name)
             (qR : (lookup R γ) .fst ≡ Rs .fst) (qP : (lookup P γ) .fst ≡ Ps .fst)
             (qs₁ : (lookup s₁ γ) .fst ≡ (codeOf t₁) .fst)
             (qs₂ : (lookup s₂ γ) .fst ≡ (codeOf t₂) .fst)
             (qa₁ : (lookup a₁ γ) .fst ≡ # (arity t₁))
             (qa₂ : (lookup a₂ γ) .fst ≡ # (arity t₂))
             (qe₁ : (lookup e₁ γ) .fst ≡ env (pfam t₁))
             (qe₂ : (lookup e₂ γ) .fst ≡ env (pfam t₂)) where
      private
        codeSame : (lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst → codeOf t₂ ≡ codeOf t₁
        codeSame q = Σ≡Prop (λ x → (x ∈ Lset ω) .fst .snd) (sym qs₂ ∙ q ∙ qs₁)

        codeBack : codeOf t₂ ≡ codeOf t₁ → (lookup s₂ γ) .fst ≡ (lookup s₁ γ) .fst
        codeBack ec = qs₂ ∙ cong (λ p → p .fst) ec ∙ sym qs₁

        shiftEnv : (ek : arity t₂ ≡ arity t₁)
                 → (lookup e₂ γ) .fst
                 ≡ env (λ i → ix (lookup i (subst (Vec ⟪ A ⟫) ek (params t₂))))
        shiftEnv ek = qe₂ ∙ sym (envShift t₂ ek)

      order-in : t₁ ≺ₙ t₂ → ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯
      order-in (inl h) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inl (subst (λ z → pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ z)
                (sym qR)
                (subst2 (λ y z → pr y z ∈ᵗ Rs .fst) (sym qs₁) (sym qs₂)
                  (Rfill (codeOf t₁) (codeOf t₂) h))))
      order-in (inr (ec , inl h)) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inr (codeBack ec , inl
          (subst2 (λ y z → y ∈ᵗ z) (sym qa₁) (sym qa₂)
            (#mono (arity t₁) (arity t₂) h))))
      order-in (inr (ec , inr (ek , hv))) = ≺At-in R P s₁ a₁ e₁ s₂ a₂ e₂ γ
        (inr (codeBack ec , inr (qa₂ ∙ cong #_ ek ∙ sym qa₁
          , lex-fill P a₁ e₁ e₂ γ t₁ t₂ qP qa₁ ek qe₁ (shiftEnv ek)
              (vec-lex (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂))
                (transport (sym (vecShift ek (params t₁) (params t₂))) hv)))))

      order-out : ⟨ γ ⊨ ≺At R P s₁ a₁ e₁ s₂ a₂ e₂ ⟩♯ → ∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]
      order-out h = bind♯ (≺At-out R P s₁ a₁ e₁ s₂ a₂ e₂ γ h) read
        where
        read : Below R P s₁ a₁ e₁ s₂ a₂ e₂ γ → ∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]
        read (inl k) = ∣ inl (Rrep (codeOf t₁) (codeOf t₂)
          (subst2 (λ y z → pr y z ∈ᵗ Rs .fst) qs₁ qs₂
            (subst (λ z → pr ((lookup s₁ γ) .fst) ((lookup s₂ γ) .fst) ∈ᵗ z)
              qR k))) ∣♯
        read (inr (q , inl k)) = ∣ inr (codeSame q , inl
          (#∈#-elim (arity t₁) (arity t₂)
            (subst2 (λ y z → y ∈ᵗ z) qa₁ qa₂ k))) ∣♯
        read (inr (q , inr (q' , dif))) = map♯ atLex
          (lex-read P a₁ e₁ e₂ γ t₁ t₂ qP qa₁ ek qe₁ (shiftEnv ek) dif)
          where
          ek : arity t₂ ≡ arity t₁
          ek = #-inj′ (sym qa₂ ∙ q' ∙ qa₁)
          atLex : Lex (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂)) → t₁ ≺ₙ t₂
          atLex lx = inr (codeSame q , inr (ek
            , transport (vecShift ek (params t₁) (params t₂))
                (lex-vec (params t₁) (subst (Vec ⟪ A ⟫) ek (params t₂)) lx)))
```

</div>
</details>

</div>
</details>

