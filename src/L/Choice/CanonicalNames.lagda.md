```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Canonical names for successor-stage members
<!--zh-->
# 后继层元素的典范名字
<!--ja-->
# 後者段階の要素の正準な名前
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
A member of a successor stage is determined by a formula and finitely many parameters from the preceding stage. This chapter packages these data as a name, proves that every definable subset of a stage has a name (`names-complete`{.Agda}), and well-orders the names (`nameOrder`{.Agda}) so that a least representative can be chosen. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
后继层的元素由一条公式及前一层中的有限多个参数确定。本章把这些数据封装为名字，证明一个层的每个可定义子集都有名字 (`names-complete`{.Agda})，并把名字良序化 (`nameOrder`{.Agda})，以便选出最小代表。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
後者段階の要素は、論理式と前の段階の有限個のパラメータによって定まる。本章はこのデータを名前としてまとめ、段階の各定義可能部分集合が名前をもつことを示し (`names-complete`{.Agda})、名前を整列して (`nameOrder`{.Agda}) 最小の代表を選べるようにする。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.CanonicalNames {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import Base.InternalClassical using ( Ω♯r→Ω₀r; Ω♯r→NR; module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Semantics
open import FOL.Manipulation.ConstantMapping using ( mapTm; embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs₁ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sett; sep; trunc; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; ↪-inj )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( self∈sucV; #_; ω )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr; module VCode )
open import L.Constructible {ℓ} Ωr using ( Lset; Lset-mono; 𝒟ₒ; 𝒟ₒ-inv )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Ordinal {ℓ} Ωr using ( numeral-ord; #∈ω )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ωr using ( pr∈Lset-suc )
open import L.Choice.FiniteStageOrders {ℓ} Ωr using ( Limit; inSome; limitOrder; Tri-map )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; SWO♯; IsLeast; leastExists )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat using ( +-comm )
open import Cubical.Foundations.Prelude using ( toPathP )
open import Cubical.Data.Sigma using ( ΣPathP )
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
open import Cubical.Data.Nat.Order using ( _<_; <-trans; ¬m<m; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Induction.WellFounded using ( module WFI )
```

```agda
private
  AtStage : S → Type (ℓ-suc ℓ)
  AtStage x = Σ[ k ∶ ℕ ] (x ∈ᵗ Lset (# k))

  raiseTo : (x : S) (d k : ℕ) → x ∈ᵗ Lset (# k) → x ∈ᵗ Lset (# (d + k))
  raiseTo x 0       k h = h
  raiseTo x (suc d) k h = Lset-mono (self∈sucV (# (d + k))) (raiseTo x d k h)

numeral∈limit : (k : ℕ) → (# k) ∈ᵗ Lset ω
numeral∈limit k = Lset-mono (#∈ω (suc k)) (ord∈Lset-suc (# k) (numeral-ord k))

pr∈limit : (x y : S) → x ∈ᵗ Lset ω → y ∈ᵗ Lset ω → pr x y ∈ᵗ Lset ω
pr∈limit x y hx hy = rec♯ ((pr x y ∈ Lset ω) .fst) ((pr x y ∈ Lset ω) .snd)
  (λ atX → rec♯ ((pr x y ∈ Lset ω) .fst) ((pr x y ∈ Lset ω) .snd) (both atX) (inSome y hy))
  (inSome x hx)
  where
  both : AtStage x → AtStage y → pr x y ∈ᵗ Lset ω
  both (j , hj) (k , hk) = Lset-mono (#∈ω (suc (suc (k + j))))
    (pr∈Lset-suc (# (k + j)) x y (raiseTo x k j hj)
      (subst (λ n → y ∈ᵗ Lset (# n)) (+-comm j k) (raiseTo y j k hk)))

tag∈limit : (k : ℕ) (x : S) → x ∈ᵗ Lset ω → VCode.mkTag k x ∈ᵗ Lset ω
tag∈limit k x h = pr∈limit (# k) x (numeral∈limit k) h

codeTm∈limit : ∀ {n} (t : Term (⊥* {ℓ}) n) → VCode.⌜ mapTm ⊥*-rec t ⌝ᵗ ∈ᵗ Lset ω
codeTm∈limit (con c) = ⊥*-rec c
codeTm∈limit (var i) = tag∈limit 1 (# (toℕ i)) (numeral∈limit (toℕ i))

code∈limit : ∀ {n} (χ : Formula (⊥* {ℓ}) n) → VCode.⌜ embed χ ⌝ ∈ᵗ Lset ω
code∈limit (t ∈̇ u)  = tag∈limit 0 _ (pr∈limit _ _ (codeTm∈limit t) (codeTm∈limit u))
code∈limit (t ≐ u)  = tag∈limit 1 _ (pr∈limit _ _ (codeTm∈limit t) (codeTm∈limit u))
code∈limit (φ ∧̇ ψ)  = tag∈limit 2 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
code∈limit (φ ∨̇ ψ)  = tag∈limit 3 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
code∈limit (φ ⇒̇ ψ)  = tag∈limit 4 _ (pr∈limit _ _ (code∈limit φ) (code∈limit ψ))
code∈limit ⊥̇        = tag∈limit 5 _ (numeral∈limit 0)
code∈limit (∃̇ φ)    = tag∈limit 6 _ (code∈limit φ)
code∈limit (∀̇ φ)    = tag∈limit 7 _ (code∈limit φ)
code∈limit (∀̇∈ t φ) = tag∈limit 8 _ (pr∈limit _ _ (codeTm∈limit t) (code∈limit φ))
code∈limit (∃̇∈ t φ) = tag∈limit 9 _ (pr∈limit _ _ (codeTm∈limit t) (code∈limit φ))
```

```agda
limitCode : ∀ {n} → Formula (⊥* {ℓ}) n → Limit
limitCode χ = VCode.⌜ embed χ ⌝ , code∈limit χ

code-shift : {i j : ℕ} (e : i ≡ j) (χ : Formula (⊥* {ℓ}) (suc i))
           → VCode.⌜ embed (subst (λ k → Formula (⊥* {ℓ}) (suc k)) e χ) ⌝ ≡ VCode.⌜ embed χ ⌝
code-shift e χ = sym (constSubstCommSlice
  (λ k → Formula (⊥* {ℓ}) (suc k)) S (λ _ ψ → VCode.⌜ embed ψ ⌝) e χ)

private
  eraseTm : ∀ {n} → Term S (suc n) → Term (⊥* {ℓ}) (suc n)
  eraseTm (con x) = var zero
  eraseTm (var i) = var i

  eraseFo : ∀ {n} → Formula S (suc n) → Formula (⊥* {ℓ}) (suc n)

  eraseFo (t ∈̇ u)  = eraseTm t ∈̇ eraseTm u
  eraseFo (t ≐ u)  = eraseTm t ≐ eraseTm u
  eraseFo (φ ∧̇ ψ)  = eraseFo φ ∧̇ eraseFo ψ
  eraseFo (φ ∨̇ ψ)  = eraseFo φ ∨̇ eraseFo ψ
  eraseFo (φ ⇒̇ ψ)  = eraseFo φ ⇒̇ eraseFo ψ

  eraseFo ⊥̇        = ⊥̇
  eraseFo (∃̇ φ)    = ∃̇ eraseFo φ
  eraseFo (∀̇ φ)    = ∀̇ eraseFo φ
  eraseFo (∀̇∈ t φ) = ∀̇∈ (eraseTm t) (eraseFo φ)
  eraseFo (∃̇∈ t φ) = ∃̇∈ (eraseTm t) (eraseFo φ)

  eraseTm-embed : ∀ {n} (t : Term (⊥* {ℓ}) (suc n))
                → eraseTm (mapTm ⊥*-rec t) ≡ t
  eraseTm-embed (con c) = ⊥*-rec c
  eraseTm-embed (var i) = refl

  eraseFo-embed : ∀ {n} (χ : Formula (⊥* {ℓ}) (suc n)) → eraseFo (embed χ) ≡ χ

  eraseFo-embed (t ∈̇ u)  = cong₂ _∈̇_ (eraseTm-embed t) (eraseTm-embed u)
  eraseFo-embed (t ≐ u)  = cong₂ _≐_ (eraseTm-embed t) (eraseTm-embed u)
  eraseFo-embed (φ ∧̇ ψ)  = cong₂ _∧̇_ (eraseFo-embed φ) (eraseFo-embed ψ)
  eraseFo-embed (φ ∨̇ ψ)  = cong₂ _∨̇_ (eraseFo-embed φ) (eraseFo-embed ψ)
  eraseFo-embed (φ ⇒̇ ψ)  = cong₂ _⇒̇_ (eraseFo-embed φ) (eraseFo-embed ψ)

  eraseFo-embed ⊥̇        = refl
  eraseFo-embed (∃̇ φ)    = cong ∃̇_ (eraseFo-embed φ)
  eraseFo-embed (∀̇ φ)    = cong ∀̇_ (eraseFo-embed φ)
  eraseFo-embed (∀̇∈ t φ) = cong₂ ∀̇∈ (eraseTm-embed t) (eraseFo-embed φ)
  eraseFo-embed (∃̇∈ t φ) = cong₂ ∃̇∈ (eraseTm-embed t) (eraseFo-embed φ)

code-inj : ∀ {n} (χ ψ : Formula (⊥* {ℓ}) (suc n))
         → VCode.⌜ embed χ ⌝ ≡ VCode.⌜ embed ψ ⌝ → χ ≡ ψ
code-inj χ ψ e = sym (eraseFo-embed χ)
               ∙ cong eraseFo (VCode.⌜⌝-inj (embed χ) (embed ψ) e)
               ∙ eraseFo-embed ψ
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Naming (A : S) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module DA = DefOf A
  open DA using ( _⊨ᵐ_ )

  Name : Type ℓ
  Name = Σ[ k ∶ ℕ ] (Formula (⊥* {ℓ}) (suc k) × Vec ⟪ A ⟫ k)

  arity : Name → ℕ
  arity a = a .fst

  formula : (a : Name) → Formula (⊥* {ℓ}) (suc (arity a))
  formula a = a .snd .fst

  params : (a : Name) → Vec ⟪ A ⟫ (arity a)
  params a = a .snd .snd

  codeOf : Name → Limit
  codeOf a = limitCode (formula a)

  private module SemM = FOL.Semantics DA.𝒮M (sheafTruth DA.SM)

  private
    subsetOf : (⟪ A ⟫ → hProp ℓ) → S
    subsetOf P = sett (Σ[ m ∶ ⟪ A ⟫ ] ⟨ P m ⟩) (λ p → ⟪ A ⟫↪ (p .fst))

  environment : (a : Name) → ⟪ A ⟫ → Vec DA.SM (suc (arity a))
  environment a m = DA.ι m ∷ map DA.ι (params a)

  satAt : (a : Name) → ⟪ A ⟫ → hProp ℓ
  satAt a m = DA.⊨ᵐ-small (embed (formula a)) (environment a m) .fst

  denote : Name → S
  denote a = subsetOf (satAt a)

  denote-mem : (a : Name) (m : ⟪ A ⟫)
             → (⟪ A ⟫↪ m ∈ˢ denote a) ≡ (environment a m ⊨ᵐ embed (formula a))
  denote-mem a m = hProp♯≡ fwd bwd
    where
    fwd : ⟪ A ⟫↪ m ∈ᵗ denote a → ⟨ environment a m ⊨ᵐ embed (formula a) ⟩♯
    fwd = rec♯ ((environment a m ⊨ᵐ embed (formula a)) .fst) ((environment a m ⊨ᵐ embed (formula a)) .snd)
      λ t → invEq (DA.⊨ᵐ-small (embed (formula a)) (environment a m) .snd)
              (subst (λ v → ⟨ satAt a v ⟩) (↪-inj {v = A} (t .snd)) (t .fst .snd))
    bwd : ⟨ environment a m ⊨ᵐ embed (formula a) ⟩♯ → ⟪ A ⟫↪ m ∈ᵗ denote a
    bwd h = ∣ (m , s) , refl ∣♯
      where
      s : ⟨ satAt a m ⟩
      s = equivFun (DA.⊨ᵐ-small (embed (formula a)) (environment a m) .snd) h
```

```agda
  nameOf : Formula ⟪ A ⟫ 1 → Name
  nameOf φ = countFo φ , (absFo φ , constantsFo φ)

  private
    emptySat : (f : ⊥* {ℓ} → DA.SM) {n : ℕ} → Vec DA.SM n → Formula (⊥* {ℓ}) n → Ω♯ ℓ
    emptySat f γ χ = γ ⊨ᶠ χ
      where open SemM.At (⊥* {ℓ}) f using () renaming ( _⊨_ to _⊨ᶠ_ )

    sameReading : (λ (b : ⊥* {ℓ}) → DA.ι (⊥*-rec b)) ≡ ⊥*-rec
    sameReading = funExt (λ b → ⊥*-rec b)

    absSat : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫)
           → (environment (nameOf φ) m ⊨ᵐ embed (formula (nameOf φ))) ≡ ((DA.ι m ∷ []) ⊨ᵐ φ)
    absSat φ m =
        embed-⊨ DA.𝒮M DA.ι (absFo φ) (environment (nameOf φ) m)
      ∙ cong (λ f → emptySat f (environment (nameOf φ) m) (absFo φ)) sameReading
      ∙ sym (⊨-abs₁ DA.𝒮M DA.ι φ (DA.ι m))

    satAt-abs : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → satAt (nameOf φ) m ≡ DA.smallSat φ m
    satAt-abs φ m = ⇔toPath fwd bwd
      where
      fwd : ⟨ satAt (nameOf φ) m ⟩ → ⟨ DA.smallSat φ m ⟩
      fwd h = DA.sat← φ m (subst ⟨_⟩♯ (absSat φ m)
        (invEq (DA.⊨ᵐ-small (embed (formula (nameOf φ))) (environment (nameOf φ) m) .snd) h))
      bwd : ⟨ DA.smallSat φ m ⟩ → ⟨ satAt (nameOf φ) m ⟩
      bwd h = equivFun (DA.⊨ᵐ-small (embed (formula (nameOf φ))) (environment (nameOf φ) m) .snd)
        (subst ⟨_⟩♯ (sym (absSat φ m)) (DA.sat→ φ m h))

  denote-defSet : (φ : Formula ⟪ A ⟫ 1) → denote (nameOf φ) ≡ DA.defSet φ
  denote-defSet φ = cong subsetOf (funExt (satAt-abs φ))

  names-complete : (x : S) → x ∈ᵗ 𝒟ₒ A → ∥ Σ[ a ∶ Name ] (denote a ≡ x) ∥♯[ ℓ ]
  names-complete x h = map♯ (λ t → nameOf (t .fst) , (denote-defSet (t .fst) ∙ t .snd)) (𝒟ₒ-inv A x h)
```

```agda
  open SWO♯ limitOrder using () renaming
    ( _<∙_ to _≺_ ; tri∙ to ≺-tri ; irr∙ to ≺-irr ; trans∙ to ≺-trans ; wf∙ to ≺-wf )
  open SWO♯ w using () renaming
    ( _<∙_ to _≺ₚ_ ; tri∙ to ≺ₚ-tri ; irr∙ to ≺ₚ-irr ; trans∙ to ≺ₚ-trans ; wf∙ to ≺ₚ-wf )

  infix 20 _≺ᵥ_
  _≺ᵥ_ : ∀ {j k} → Vec ⟪ A ⟫ j → Vec ⟪ A ⟫ k → Type (ℓ-suc ℓ)
  []      ≺ᵥ []      = ⊥*
  []      ≺ᵥ (y ∷ q) = ⊥*
  (x ∷ p) ≺ᵥ []      = ⊥*
  (x ∷ p) ≺ᵥ (y ∷ q) = (x ≺ₚ y) ⊎ ((x ≡ y) × (p ≺ᵥ q))

  ≺ᵥ-irr : ∀ {k} (p : Vec ⟪ A ⟫ k) → p ≺ᵥ p → ⊥₀
  ≺ᵥ-irr []      h             = ⊥*-rec h
  ≺ᵥ-irr (x ∷ p) (inl h)       = ≺ₚ-irr x h
  ≺ᵥ-irr (x ∷ p) (inr (_ , h)) = ≺ᵥ-irr p h

  ≺ᵥ-trans : ∀ {i j k} (p : Vec ⟪ A ⟫ i) (q : Vec ⟪ A ⟫ j) (r : Vec ⟪ A ⟫ k)
           → p ≺ᵥ q → q ≺ᵥ r → p ≺ᵥ r
  ≺ᵥ-trans []      []      r       h k = ⊥*-rec h
  ≺ᵥ-trans []      (y ∷ q) r       h k = ⊥*-rec h
  ≺ᵥ-trans (x ∷ p) []      r       h k = ⊥*-rec h
  ≺ᵥ-trans (x ∷ p) (y ∷ q) []      h k = ⊥*-rec k
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inl h) (inl k) = inl (≺ₚ-trans x y z h k)
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inl h) (inr (e , k)) = inl (subst (λ v → x ≺ₚ v) e h)
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inr (e , h)) (inl k) = inl (subst (λ v → v ≺ₚ z) (sym e) k)
  ≺ᵥ-trans (x ∷ p) (y ∷ q) (z ∷ r) (inr (e , h)) (inr (e' , k)) =
    inr (e ∙ e' , ≺ᵥ-trans p q r h k)

  ≺ᵥ-tri : ∀ {k} (p q : Vec ⟪ A ⟫ k) → ∥ Tri (p ≺ᵥ q) (p ≡ q) (q ≺ᵥ p) ∥♯[ ℓ ]
  ≺ᵥ-tri []      []      = ∣ eq refl ∣♯
  ≺ᵥ-tri (x ∷ p) (y ∷ q) = bind♯ (≺ₚ-tri x y) decide
    where
    decide : Tri (x ≺ₚ y) (x ≡ y) (y ≺ₚ x)
           → ∥ Tri ((x ∷ p) ≺ᵥ (y ∷ q)) ((x ∷ p) ≡ (y ∷ q)) ((y ∷ q) ≺ᵥ (x ∷ p)) ∥♯[ ℓ ]
    decide (lt h) = ∣ lt (inl h) ∣♯
    decide (gt h) = ∣ gt (inl h) ∣♯
    decide (eq e) = map♯ (Tri-map (λ h → inr (e , h)) (cong₂ _∷_ e) (λ h → inr (sym e , h))) (≺ᵥ-tri p q)

  private module WV (k : ℕ) = Sheafified (_≺ᵥ_ {k} {k}) ℓ

  private
    consAcc : (k : ℕ) → WV.WellFounded♯ k → (y : ⟪ A ⟫) (q : Vec ⟪ A ⟫ k) → WV.Acc♯ (suc k) (y ∷ q)
    consAcc k prev = Sheafified.induction _≺ₚ_ ℓ ≺ₚ-wf ZY nZY stepY
      where
      ZY : ⟪ A ⟫ → hProp (ℓ-suc ℓ)
      ZY y = ((q : Vec ⟪ A ⟫ k) → WV.Acc♯ (suc k) (y ∷ q)) , isPropΠ λ _ → WV.isPropAcc♯ (suc k)
      nZY : (y : ⟪ A ⟫) → isNull ℓ (ZY y)
      nZY y P d f q = WV.nullAcc♯ (suc k) (y ∷ q) P d λ p → f p q
      stepY : (y : ⟪ A ⟫) → ((z : ⟪ A ⟫) → z ≺ₚ y → ⟨ ZY z ⟩) → ⟨ ZY y ⟩
      stepY y ihY = Sheafified.induction (_≺ᵥ_ {k} {k}) ℓ prev
        (λ q → WV.Acc♯ (suc k) (y ∷ q) , WV.isPropAcc♯ (suc k)) (λ q → WV.nullAcc♯ (suc k) (y ∷ q)) stepQ
        where
        below : (q : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ q → WV.Acc♯ (suc k) (y ∷ r))
              → (s : Vec ⟪ A ⟫ (suc k)) → s ≺ᵥ (y ∷ q) → WV.Acc♯ (suc k) s
        below q ihQ (z ∷ r) (inl h)       = ihY z h r
        below q ihQ (z ∷ r) (inr (e , h)) = subst (λ v → WV.Acc♯ (suc k) (v ∷ r)) (sym e) (ihQ r h)
        stepQ : (q : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ q → WV.Acc♯ (suc k) (y ∷ r))
              → WV.Acc♯ (suc k) (y ∷ q)
        stepQ q ihQ = WV.acc (below q ihQ)

    nil-acc : (r : Vec ⟪ A ⟫ 0) → r ≺ᵥ [] → WV.Acc♯ 0 r
    nil-acc [] h = ⊥*-rec h

  ≺ᵥ-wf : (k : ℕ) → WV.WellFounded♯ k
  ≺ᵥ-wf 0       []      = WV.acc nil-acc
  ≺ᵥ-wf (suc k) (x ∷ p) = consAcc k (≺ᵥ-wf k) x p

  private
    ≺ᵥ-subst-left : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ i) (q : Vec ⟪ A ⟫ k)
                  → (subst (Vec ⟪ A ⟫) e p ≺ᵥ q) ≡ (p ≺ᵥ q)
    ≺ᵥ-subst-left e p q = sym (constSubstCommSlice (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → v ≺ᵥ q) e p)

    ≺ᵥ-subst-right : {i j k : ℕ} (e : i ≡ j) (p : Vec ⟪ A ⟫ k) (q : Vec ⟪ A ⟫ i)
                   → (p ≺ᵥ subst (Vec ⟪ A ⟫) e q) ≡ (p ≺ᵥ q)
    ≺ᵥ-subst-right e p q = sym (constSubstCommSlice (Vec ⟪ A ⟫) (Type (ℓ-suc ℓ)) (λ _ v → p ≺ᵥ v) e q)
```

```agda
  infix 20 _≺ₙ_
  _≺ₙ_ : Name → Name → Type (ℓ-suc ℓ)
  a ≺ₙ b = (codeOf a ≺ codeOf b)
         ⊎ ((codeOf b ≡ codeOf a) × ((arity a < arity b) ⊎ ((arity b ≡ arity a) × (params a ≺ᵥ params b))))

  ≺ₙ-irr : (a : Name) → a ≺ₙ a → ⊥₀
  ≺ₙ-irr a (inl h)                 = ≺-irr (codeOf a) h
  ≺ₙ-irr a (inr (_ , inl h))       = ¬m<m h
  ≺ₙ-irr a (inr (_ , inr (_ , h))) = ≺ᵥ-irr (params a) h

  ≺ₙ-trans : (a b c : Name) → a ≺ₙ b → b ≺ₙ c → a ≺ₙ c
  ≺ₙ-trans a b c (inl h) (inl k) = inl (≺-trans (codeOf a) (codeOf b) (codeOf c) h k)
  ≺ₙ-trans a b c (inl h) (inr (q , _)) = inl (subst (λ v → codeOf a ≺ v) (sym q) h)
  ≺ₙ-trans a b c (inr (q , _)) (inl k) = inl (subst (λ v → v ≺ codeOf c) q k)
  ≺ₙ-trans a b c (inr (q , inl h)) (inr (q' , inl k)) = inr (q' ∙ q , inl (<-trans h k))
  ≺ₙ-trans a b c (inr (q , inl h)) (inr (q' , inr (e , _))) =
    inr (q' ∙ q , inl (subst (λ j → arity a < j) (sym e) h))
  ≺ₙ-trans a b c (inr (q , inr (e , _))) (inr (q' , inl k)) =
    inr (q' ∙ q , inl (subst (λ j → j < arity c) e k))
  ≺ₙ-trans a b c (inr (q , inr (e , h))) (inr (q' , inr (e' , k))) =
    inr (q' ∙ q , inr (e' ∙ e , ≺ᵥ-trans (params a) (params b) (params c) h k))

  ≺ₙ-tri : (a b : Name) → ∥ Tri (a ≺ₙ b) (a ≡ b) (b ≺ₙ a) ∥♯[ ℓ ]
  ≺ₙ-tri a b = bind♯ (≺-tri (codeOf a) (codeOf b)) byCodes
    where
    T : Type (ℓ-suc ℓ)
    T = Tri (a ≺ₙ b) (a ≡ b) (b ≺ₙ a)

    byCodes : Tri (codeOf a ≺ codeOf b) (codeOf a ≡ codeOf b) (codeOf b ≺ codeOf a) → ∥ T ∥♯[ ℓ ]
    byCodes (lt h) = ∣ lt (inl h) ∣♯
    byCodes (gt h) = ∣ gt (inl h) ∣♯
    byCodes (eq ec) = byArities (arity a ≟ arity b)
      where
      byArities : NatOrder.Trichotomy (arity a) (arity b) → ∥ T ∥♯[ ℓ ]
      byArities (NatOrder.lt h) = ∣ lt (inr (sym ec , inl h)) ∣♯
      byArities (NatOrder.gt h) = ∣ gt (inr (ec , inl h)) ∣♯
      byArities (NatOrder.eq e) = map♯ byParams (≺ᵥ-tri shifted (params b))
        where
        shifted : Vec ⟪ A ⟫ (arity b)
        shifted = subst (Vec ⟪ A ⟫) e (params a)

        sameFormula : subst (λ k → Formula (⊥* {ℓ}) (suc k)) e (formula a) ≡ formula b
        sameFormula = code-inj (subst (λ k → Formula (⊥* {ℓ}) (suc k)) e (formula a)) (formula b)
          (code-shift e (formula a) ∙ cong (λ p → p .fst) ec)

        byParams : Tri (shifted ≺ᵥ params b) (shifted ≡ params b) (params b ≺ᵥ shifted) → T
        byParams (lt h) = lt (inr (sym ec , inr (sym e , transport (≺ᵥ-subst-left e (params a) (params b)) h)))
        byParams (gt h) = gt (inr (ec , inr (e , transport (≺ᵥ-subst-right e (params b) (params a)) h)))
        byParams (eq ep) = eq (ΣPathP (e , ΣPathP (toPathP sameFormula , toPathP ep)))
```

```agda
  private module WN = Sheafified _≺ₙ_ ℓ

  private
    accAtParam : (c : Limit) → ((b : Name) → codeOf b ≺ c → WN.Acc♯ b)
               → (k : ℕ) → ((b : Name) → codeOf b ≡ c → arity b < k → WN.Acc♯ b)
               → (p : Vec ⟪ A ⟫ k)
               → (a : Name) → codeOf a ≡ c → (ek : arity a ≡ k) → subst (Vec ⟪ A ⟫) ek (params a) ≡ p
               → WN.Acc♯ a
    accAtParam c ihC k ihK = Sheafified.induction (_≺ᵥ_ {k} {k}) ℓ (≺ᵥ-wf k) Z nZ step
      where
      Z : Vec ⟪ A ⟫ k → hProp (ℓ-suc ℓ)
      Z p = ((a : Name) → codeOf a ≡ c → (ek : arity a ≡ k) → subst (Vec ⟪ A ⟫) ek (params a) ≡ p → WN.Acc♯ a)
          , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WN.isPropAcc♯
      nZ : (p : Vec ⟪ A ⟫ k) → isNull ℓ (Z p)
      nZ p P d f a qc ek qp = WN.nullAcc♯ a P d λ x → f x a qc ek qp
      step : (p : Vec ⟪ A ⟫ k) → ((r : Vec ⟪ A ⟫ k) → r ≺ᵥ p → ⟨ Z r ⟩) → ⟨ Z p ⟩
      step p ihp a qc ek qp = WN.acc down
        where
        down : (b : Name) → b ≺ₙ a → WN.Acc♯ b
        down b (inl h)           = ihC b (subst (λ v → codeOf b ≺ v) qc h)
        down b (inr (q , inl h)) = ihK b (sym q ∙ qc) (subst (λ j → arity b < j) ek h)
        down b (inr (q , inr (e , h))) = ihp pb hb b (sym q ∙ qc) eb refl
          where
          eb : arity b ≡ k
          eb = sym e ∙ ek
          pb : Vec ⟪ A ⟫ k
          pb = subst (Vec ⟪ A ⟫) eb (params b)
          hb : pb ≺ᵥ p
          hb = subst (λ v → pb ≺ᵥ v) qp
            (transport (sym (≺ᵥ-subst-right ek pb (params a)))
              (transport (sym (≺ᵥ-subst-left eb (params b) (params a))) h))

    accAtArity : (c : Limit) → ((b : Name) → codeOf b ≺ c → WN.Acc♯ b)
               → (k : ℕ) → (a : Name) → codeOf a ≡ c → arity a ≡ k → WN.Acc♯ a
    accAtArity c ihC = WFI.induction <-wellfounded outer
      where
      outer : (k : ℕ) → ((m : ℕ) → m < k → (a : Name) → codeOf a ≡ c → arity a ≡ m → WN.Acc♯ a)
            → (a : Name) → codeOf a ≡ c → arity a ≡ k → WN.Acc♯ a
      outer k rk a qc ek = accAtParam c ihC k (λ b q h → rk (arity b) h b q refl)
        (subst (Vec ⟪ A ⟫) ek (params a)) a qc ek refl

  ≺ₙ-wf : WN.WellFounded♯
  ≺ₙ-wf a = Sheafified.induction _≺_ ℓ ≺-wf ZC nZC stepC (codeOf a) a refl
    where
    ZC : Limit → hProp (ℓ-suc ℓ)
    ZC c = ((a : Name) → codeOf a ≡ c → WN.Acc♯ a) , isPropΠ λ _ → isPropΠ λ _ → WN.isPropAcc♯
    nZC : (c : Limit) → isNull ℓ (ZC c)
    nZC c P d f a q = WN.nullAcc♯ a P d λ p → f p a q
    stepC : (c : Limit) → ((c' : Limit) → c' ≺ c → ⟨ ZC c' ⟩) → ⟨ ZC c ⟩
    stepC c ihC a qc = accAtArity c (λ b h → ihC (codeOf b) h b refl) (arity a) a qc refl
```

```agda
  nameOrder : SWO♯ Name
  nameOrder = record
    { _<∙_   = _≺ₙ_
    ; tri∙   = ≺ₙ-tri
    ; irr∙   = ≺ₙ-irr
    ; trans∙ = ≺ₙ-trans
    ; wf∙    = ≺ₙ-wf }

  Denotes : S → Name → Ω♯ ℓ
  Denotes x a = ((denote a ≡ x) , trunc (denote a) x) , λ P d f → sep P d (denote a) x f

  leastName : (x : S) → ∥ Σ[ a ∶ Name ] ⟨ Denotes x a ⟩♯ ∥♯[ ℓ ]
            → ∥ Σ[ a ∶ Name ] IsLeast nameOrder (Denotes x) a ∥♯[ ℓ ]
  leastName x = leastExists nameOrder (Classical.excluded-middle (Ω♯r→NR Ωr)) (Denotes x)
```

</div>
</details>

