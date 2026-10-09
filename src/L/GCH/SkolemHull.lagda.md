```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Building and collapsing a Skolem hull
<!--zh-->
# 构造并塌缩 Skolem 壳
<!--ja-->
# Skolem 包を構成して崩壊させる
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter builds the Skolem hull of a starting set inside a constructible stage, proves that the hull is an elementary substructure of the stage, and collapses it onto a transitive set by the Mostowski collapse, a membership-preserving bijection (`CollapseIso`{.Agda}). It also records how satisfaction and bounded formulas travel across the collapse. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造[层]{.term-ref #stage}内对起始集合作 Skolem 壳，证明壳在该[层]{.term-ref #stage}中是初等子结构，再经 Mostowski 塌缩这一保持成员关系的双射把它塌缩到传递集上 (`CollapseIso`{.Agda})，并整理满足关系与有界公式如何跨过这次塌缩。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能段階の中で始集合の Skolem 包を作り、包がその段階の初等部分構造であることを示し、所属を保つ全単射である Mostowski 崩壊によって推移的集合へ崩壊させる (`CollapseIso`{.Agda})。また、充足関係と有界論理式が崩壊を越えてどう移るかを整理する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.SkolemHull {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSheaf; sepSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯
        ; bind♯; module Connectives; absurd♯; isSheafΣnull; extract )
open import Base.Resizing using ( Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing→NullResizing )
open import Base.InternalClassical using ( module Classical; internal-excluded-middle )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView; _↾_; module Pullback )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism; TruthValues )
open import FOL.Syntax using
  ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Absoluteness
import FOL.Manipulation.ConstantOccurrences
import FOL.Semantics
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm; mapFo-comp; embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨; mapΔ₀; ⊨-map )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sett; sep; trunc; 𝒮ᵥ; isSheafV♯; extensionality )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; ⁅_⁆s; singl←; sucV; ω; separate; separate→; separate← )
open import V.Collapse {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( module Collapse; isExt; isTrans )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅∈𝒟ₒ; Lset-suc )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( 𝒮ʟ; isTransV; IsOrd; Lset; Lset-in; Lset-out; Lset-mono; 𝒟ₒ; Lset-trans )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; ω-ord; #∈ω; ∅-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset→∈; rank-Lset )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord-tri )
open import L.Rank {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( rank-fix )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; isPropIsLeast; isPropLeastOf; nullIsLeast; module Least )
open import L.Choice.StageOrders {ℓ} Ω♯⁺r using ( orderAt )
open import L.Coding.CodeConstructibility {ℓ} Ω♯⁺r using ( _∪_; cup-out; cup-inl; cup-inr; sgl-out )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (Ω♯⁺Resizing→NullResizing Ω♯⁺r) using ( null→stable; byCases )
```

```agda
open import Cubical.Data.Vec using ( _++_ )
```

```agda
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
module CS = ZFStructure 𝒮ʟ using ( S )
module Cnt = FOL.Manipulation.ConstantOccurrences.ZeroOccurrences CS.S using ( erase; erase-inv )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TermAlgebra (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
                   (toSet : ZFStructure.S 𝒮 → V♯)
                   (wo : SWO♯ (ZFStructure.S 𝒮))
                   (sheafS : isSheaf ℓ (ZFStructure.S 𝒮))
                   (junk : ZFStructure.S 𝒮)
                   {K : Type ℓ} (emb : K → ZFStructure.S 𝒮) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ZFStructure 𝒮 using () renaming ( S to S𝒮 ; isSetS to isSetS𝒮 )
  private module Sem = FOL.Semantics 𝒮 (sheafTruth S𝒮)
  module At0 = Sem.At (⊥* {ℓ}) ⊥*-rec using ( _⊨_ )

  _⊨₀_ : {n : ℕ} → Vec S𝒮 n → Formula (⊥* {ℓ}) n → Ω♯⁺ ℓ
  _⊨₀_ = At0._⊨_

  data Code : Type ℓ where
    base : K → Code
    wit  : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec Code k → Code

  Sat : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec S𝒮 k → Type (ℓ-suc ℓ)
  Sat k ψ vs = ∥ Σ[ a ∶ S𝒮 ] ⟨ (a ∷ vs) ⊨₀ ψ ⟩♯ ∥♯[ ℓ ]

  private module LW = Least Ω♯⁺r wo isSetS𝒮 sheafS

  private
    Pred : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec S𝒮 k → S𝒮 → Ω♯⁺ ℓ
    Pred k ψ vs a = (a ∷ vs) ⊨₀ ψ

    Wants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → S𝒮 → hProp (ℓ-suc ℓ)
    Wants k ψ vs y = (((w : Sat k ψ vs) → IsLeast wo (Pred k ψ vs) y) × ((Sat k ψ vs → ⊥₀) → y ≡ junk))
                   , isProp× (isPropΠ λ _ → isPropIsLeast wo (Pred k ψ vs) y) (isPropΠ λ _ → isSetS𝒮 _ _)

    nullWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (y : S𝒮) → isNull ℓ (Wants k ψ vs y)
    nullWants k ψ vs y P d f =
        (λ w → nullIsLeast wo (Pred k ψ vs) y P d λ p → f p .fst w)
      , (λ n → sepSheaf sheafS P d y junk λ p → f p .snd n)

    uniqueWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (y y' : S𝒮)
                → ⟨ Wants k ψ vs y ⟩ → ⟨ Wants k ψ vs y' ⟩ → y ≡ y'
    uniqueWants k ψ vs y y' h h' =
      byCases ∥ Σ[ a ∶ S𝒮 ] ⟨ Pred k ψ vs a ⟩♯ ∥♯ₚ[ ℓ ] ((y ≡ y') , isSetS𝒮 y y')
        (λ P d f → sepSheaf sheafS P d y y' f)
        (λ w → cong (λ u → u .fst)
                 (isPropLeastOf wo isSetS𝒮 sheafS (Pred k ψ vs) (y , h .fst w) (y' , h' .fst w)))
        (λ n → h .snd n ∙ sym (h' .snd n))

    existsWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k)
                → ∥ Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩ ∥♯[ ℓ ]
    existsWants k ψ vs =
      byCases ∥ Σ[ a ∶ S𝒮 ] ⟨ Pred k ψ vs a ⟩♯ ∥♯ₚ[ ℓ ] ∥ Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
        (λ w → ∣ LW.leastOf (Pred k ψ vs) w .fst
               , ((λ _ → LW.leastOf (Pred k ψ vs) w .snd) , (λ n → ⊥₀-rec (n w))) ∣♯)
        (λ n → ∣ junk , ((λ w → ⊥₀-rec (n w)) , (λ _ → refl)) ∣♯)

  opaque
    choose : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩
    choose k ψ vs = extract sheafS (Wants k ψ vs) (nullWants k ψ vs) (uniqueWants k ψ vs) (existsWants k ψ vs)

    search : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → Sat k ψ vs → S𝒮
    search k ψ vs w = LW.leastOf (Pred k ψ vs) w .fst

    search-least : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (w : Sat k ψ vs)
                 → IsLeast wo (Pred k ψ vs) (search k ψ vs w)
    search-least k ψ vs w = LW.leastOf (Pred k ψ vs) w .snd

  mutual
    vals : {m : ℕ} → Vec Code m → Vec S𝒮 m
    vals [] = []
    vals (c ∷ cs') = val c ∷ vals cs'

    val : Code → S𝒮
    val (base m) = emb m
    val (wit k ψ cs) = choose k ψ (vals cs) .fst

  val-wit : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k)
          → (w : Sat k ψ (vals cs)) → val (wit k ψ cs) ≡ search k ψ (vals cs) w
  val-wit k ψ cs w = cong (λ u → u .fst)
    (isPropLeastOf wo isSetS𝒮 sheafS (Pred k ψ (vals cs))
      (_ , choose k ψ (vals cs) .snd .fst w) (_ , search-least k ψ (vals cs) w))

  val-unsat : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k)
            → (Sat k ψ (vals cs) → ⊥₀) → val (wit k ψ cs) ≡ junk
  val-unsat k ψ cs n = choose k ψ (vals cs) .snd .snd n

  vals≡map : {m : ℕ} (cs : Vec Code m) → vals cs ≡ map val cs
  vals≡map [] = refl
  vals≡map (c ∷ cs') = cong₂ _∷_ refl (vals≡map cs')

  Hull : V♯
  Hull = sett Code (λ c → toSet (val c))

  inHull : (c : Code) → toSet (val c) ∈ᵗ Hull
  inHull c = ∣ c , refl ∣♯

  closed : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k) → Sat k ψ (vals cs)
         → ∥ Σ[ a ∶ S𝒮 ] ((toSet a ∈ᵗ Hull) × ⟨ (a ∷ vals cs) ⊨₀ ψ ⟩♯) ∥♯[ ℓ ]
  closed k ψ cs w = ∣ val (wit k ψ cs) , (inHull (wit k ψ cs) , choose k ψ (vals cs) .snd .fst w .fst) ∣♯
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatTransfer (MA MB : S → hProp (ℓ-suc ℓ)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  SA : Type (ℓ-suc ℓ)
  SA = Σ[ x ∶ S ] ⟨ MA x ⟩

  SB : Type (ℓ-suc ℓ)
  SB = Σ[ x ∶ S ] ⟨ MB x ⟩

  module SemA = FOL.Semantics (𝒮ᵥ ↾ MA) (sheafTruth SA) using ( module At )
  module SemB = FOL.Semantics (𝒮ᵥ ↾ MB) (sheafTruth SB) using ( module At )
  open SemA.At SA id using () renaming ( _⊨_ to _⊨ᴬ_ )
  open SemB.At SB id renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )

  Agree : (SA → SB) → Type (ℓ-suc (ℓ-suc ℓ))
  Agree g = (n : ℕ) (φ : Formula SA n) (δ : Vec SA n) → (δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)

  Witness : (SA → SB) → Type (ℓ-suc ℓ)
  Witness g = (n : ℕ) (φ : Formula SA (suc n)) (δ : Vec SA n)
            → ⟨ map g δ ⊨ᴮ mapFo g (∃̇ φ) ⟩♯
            → ∥ Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯ ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Along (g : SA → SB)
    (at∈ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n) → (δ ⊨ᴬ (t ∈̇ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ∈̇ u)))
    (at≐ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n) → (δ ⊨ᴬ (t ≐ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ≐ u)))
    (wit : Witness g) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Performance note: `AA` and `AB` write their truth-value objects as `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MA))`{.Agda} and `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MB))`{.Agda}, the spelling that `Pullback`{.Agda} uses for the hyperdoctrines of `pull`{.Agda}. With `sheafTruth SA`{.Agda} and `sheafTruth SB`{.Agda}, which only unfold to the same objects, the check of this module did not finish within 180 s.
<!--zh-->
性能说明：`AA` 与 `AB` 把真值对象写作 `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MA))`{.Agda} 与 `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MB))`{.Agda}，与 `Pullback`{.Agda} 为 `pull`{.Agda} 的语境谓词预层所用的写法相同。若写作只在展开后才相同的 `sheafTruth SA`{.Agda} 与 `sheafTruth SB`{.Agda}，本模块的检查在 180 秒内没有完成。
<!--ja-->
性能についての注記：`AA` と `AB` は真理値対象を `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MA))`{.Agda} と `sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MB))`{.Agda} と書く。これは `Pullback`{.Agda} が `pull`{.Agda} のハイパードクトリンに使う書き方である。展開して初めて同じになる `sheafTruth SA`{.Agda} と `sheafTruth SB`{.Agda} と書くと、このモジュールの検査が 180 秒以内に終わらなかった。
<!--/-->

```agda
    private module AA = FOL.Semantics.Agree (𝒮ᵥ ↾ MA) (sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MA))) SA id
    private module AB = FOL.Semantics.Agree (𝒮ᵥ ↾ MB) (sheafTruth (ZFStructure.S (𝒮ᵥ ↾ MB))) SA g
    private module HA = Hyperdoctrine AA.H.hyperdoctrine
    private module HB = Hyperdoctrine AB.H.hyperdoctrine
    private module TB = TruthValues (sheafTruth SB)
    private module Bg = SemB.At SA g

    private
      tm : {n : ℕ} (t : Term SA n) (γ : Vec SB n) → Bg.⟦ t ⟧ γ ≡ ⟦ mapTm g t ⟧ᴮ γ
      tm (con c) γ = refl
      tm (var i) γ = refl

      mapped : {n : ℕ} (φ : Formula SA n) (γ : Vec SB n) → (γ Bg.⊨ φ) ≡ (γ ⊨ᴮ mapFo g φ)
      mapped (t ∈̇ u) γ = cong₂ (λ a b → a .fst ∈ˢ b .fst) (tm t γ) (tm u γ)
      mapped (t ≐ u) γ = cong₂ (λ a b → a .fst ≈ˢ b .fst) (tm t γ) (tm u γ)
      mapped (φ ∧̇ ψ) γ = cong₂ TB._∧_ (mapped φ γ) (mapped ψ γ)
      mapped (φ ∨̇ ψ) γ = cong₂ TB._∨_ (mapped φ γ) (mapped ψ γ)
      mapped (φ ⇒̇ ψ) γ = cong₂ TB._⇒_ (mapped φ γ) (mapped ψ γ)
      mapped ⊥̇ γ = refl
      mapped (∃̇ φ) γ = cong TB.∃[_] (funExt λ x → mapped φ (x ∷ γ))
      mapped (∀̇ φ) γ = cong TB.∀[_] (funExt λ x → mapped φ (x ∷ γ))
      mapped (∀̇∈ t φ) γ = cong TB.∀[_] (funExt λ x →
        cong₂ TB._⇒_ (cong (λ s → x .fst ∈ s .fst) (tm t γ)) (mapped φ (x ∷ γ)))
      mapped (∃̇∈ t φ) γ = cong TB.∃[_] (funExt λ x →
        cong₂ TB._∧_ (cong (λ s → x .fst ∈ s .fst) (tm t γ)) (mapped φ (x ∷ γ)))

      vecOf : {n : ℕ} → AB.H.Env n → Vec SB n
      vecOf {zero} ρ = []
      vecOf {suc n} ρ = ρ zero ∷ vecOf (λ i → ρ (suc i))

      look-vecOf : {n : ℕ} (ρ : AB.H.Env n) → AB.look (vecOf ρ) ≡ ρ
      look-vecOf ρ = funExt (go ρ)
        where
        go : {n : ℕ} (ρ : AB.H.Env n) (i : Fin n) → lookup i (vecOf ρ) ≡ ρ i
        go ρ zero = refl
        go ρ (suc i) = go (λ j → ρ (suc j)) i

      vecA : {n : ℕ} → AA.H.Env n → Vec SA n
      vecA {zero} δ = []
      vecA {suc n} δ = δ zero ∷ vecA (λ i → δ (suc i))

      vecOf-map : {n : ℕ} (δ : AA.H.Env n) → vecOf (λ i → g (δ i)) ≡ map g (vecA δ)
      vecOf-map {zero} δ = refl
      vecOf-map {suc n} δ = cong (g (δ zero) ∷_) (vecOf-map (λ i → δ (suc i)))

      toB : {n : ℕ} (ψ : Formula SA n) (ρ : AB.H.Env n) → HB.⟦ ψ ⟧ ρ ≡ (vecOf ρ ⊨ᴮ mapFo g ψ)
      toB ψ ρ = cong HB.⟦ ψ ⟧ (sym (look-vecOf ρ)) ∙ AB.agree ψ (vecOf ρ) ∙ mapped ψ (vecOf ρ)

      look-map : {n : ℕ} (δ : Vec SA n) → (λ i → g (AA.look δ i)) ≡ AB.look (map g δ)
      look-map δ = funExt λ i → go i δ
        where
        go : {n : ℕ} (i : Fin n) (δ : Vec SA n) → g (lookup i δ) ≡ lookup i (map g δ)
        go zero (x ∷ δ) = refl
        go (suc i) (x ∷ δ) = go i δ
```

<!--en-->
The transfer of elementarity needs the truth values of both structures to be classical. This is exactly Theorem 0: `internal-excluded-middle`{.Agda}, applied to the null resizing that this chapter derives from its assumption, since classicality of `sheafTruth X`{.Agda} unfolds to the theorem's statement.
<!--zh-->
初等性的传递要求两个结构的真值都是经典的。这正是定理 0：把本章由假设得到的零化命题降级交给 `internal-excluded-middle`{.Agda} 即可，因为 `sheafTruth X`{.Agda} 的经典性展开后就是定理的陈述。
<!--ja-->
初等性の移送には、両方の構造の真理値が古典的であることが要る。これはまさに定理 0 である。本章が仮定から得る零化命題リサイズを `internal-excluded-middle`{.Agda} に渡せばよい。`sheafTruth X`{.Agda} が古典的であることは、展開すると定理の主張になるからである。
<!--/-->

```agda
      classical : (X : Type (ℓ-suc ℓ)) → TruthValues.isClassical (sheafTruth X)
      classical X = internal-excluded-middle (Ω♯⁺Resizing→NullResizing Ω♯⁺r)

    pull : Morphism AB.H.hyperdoctrine AA.H.hyperdoctrine
    pull = Pullback.Along.morphism {K = SA} (𝒮ᵥ ↾ MA) (𝒮ᵥ ↾ MB) id g g (λ c → refl)
      (λ x y → sym (at∈ 2 (var zero) (var (suc zero)) (x ∷ y ∷ [])))
      (λ x y → sym (at≐ 2 (var zero) (var (suc zero)) (x ∷ y ∷ [])))

    private
      open Morphism pull using ( TarskiVaught; module Elementary )

      tarski-vaught : TarskiVaught
      tarski-vaught {n} ψ = funExt λ δ → Ω♯⁺≡ (fwd δ) (bwd δ)
        where
        P : HB.Pred (suc n)
        P = HB.⟦ ψ ⟧

        gδ : {m : ℕ} → AA.H.Env m → AB.H.Env m
        gδ δ i = g (δ i)

        cons-g : (q : SA) (δ : AA.H.Env n) → (λ i → g (AA.H.cons q δ i)) ≡ AB.H.cons (g q) (gδ δ)
        cons-g q δ = funExt λ { zero → refl ; (suc i) → refl }

        fwd : (δ : AA.H.Env n) → ⟨ HB.∃[ P ] (gδ δ) ⟩♯ → ⟨ HA.∃[ (λ ρ → P (gδ ρ)) ] δ ⟩♯
        fwd δ h = map♯ (λ u → u .fst , back u) (wit n ψ (vecA δ) (map♯ (λ v → v .fst , forth v) h))
          where
          forth : (v : Σ[ y ∶ SB ] ⟨ P (AB.H.cons y (gδ δ)) ⟩♯)
                → ⟨ (v .fst ∷ map g (vecA δ)) ⊨ᴮ mapFo g ψ ⟩♯
          forth (y , hy) = subst (λ w → ⟨ (y ∷ w) ⊨ᴮ mapFo g ψ ⟩♯) (vecOf-map δ)
            (subst ⟨_⟩♯ (toB ψ (AB.H.cons y (gδ δ))) hy)

          back : (u : Σ[ q ∶ SA ] ⟨ (g q ∷ map g (vecA δ)) ⊨ᴮ mapFo g ψ ⟩♯)
               → ⟨ P (gδ (AA.H.cons (u .fst) δ)) ⟩♯
          back (q , hq) = subst (λ w → ⟨ P w ⟩♯) (sym (cons-g q δ))
            (subst ⟨_⟩♯ (sym (toB ψ (AB.H.cons (g q) (gδ δ))))
              (subst (λ w → ⟨ (g q ∷ w) ⊨ᴮ mapFo g ψ ⟩♯) (sym (vecOf-map δ)) hq))

        bwd : (δ : AA.H.Env n) → ⟨ HA.∃[ (λ ρ → P (gδ ρ)) ] δ ⟩♯ → ⟨ HB.∃[ P ] (gδ δ) ⟩♯
        bwd δ = map♯ λ u → g (u .fst) , subst (λ w → ⟨ P w ⟩♯) (cons-g (u .fst) δ) (u .snd)

      open Elementary (AB.H.boolean (classical SB)) (AA.H.boolean (classical SA)) tarski-vaught
        using ( elementary )

    opaque
      agree : Agree g
      agree n φ δ =
          sym (AA.agree φ δ)
        ∙ sym (cong (λ h → h (AA.look δ)) (elementary φ))
        ∙ cong HB.⟦ φ ⟧ (look-map δ)
        ∙ AB.agree φ (map g δ)
        ∙ mapped φ (map g δ)
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AtStage (α : S) (ordα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Ltr : isTransV (Lset α)
  Ltr = Lset-trans α

  module AbsL = FOL.Absoluteness.Single 𝒮ᵥ (λ x → (x ∈ Lset α) .fst) Ltr using ( SM; 𝒮M; _⊨ᵐ_; ⟦_⟧ᵐ; abs₀ )

  SL : Type (ℓ-suc ℓ)
  SL = AbsL.SM

  wL : SWO♯ SL
  wL = orderAt α ordα

  sheafSL : isSheaf ℓ SL
  sheafSL = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset α) .fst) (λ x → (x ∈ Lset α) .snd)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtM (M : S) (M⊆L : (x : S) → x ∈ᵗ M → x ∈ᵗ Lset α) where
```
</summary>
<div class="submodule-fold-content">

```agda
    SM : Type (ℓ-suc ℓ)
    SM = Σ[ x ∶ S ] (x ∈ᵗ M)

    module SemM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)) (sheafTruth SM) using ( module At )
    open SemM.At SM id renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )

    inL : SM → SL
    inL c = c .fst , M⊆L (c .fst) (c .snd)

    Elementary : Type (ℓ-suc (ℓ-suc ℓ))
    Elementary = (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → (δ ⊨ᵐ φ) ≡ (map inL δ AbsL.⊨ᵐ (mapFo inL φ))

    TarskiVaught : Type (ℓ-suc ℓ)
    TarskiVaught = (n : ℕ) (φ : Formula SM (suc n)) (δ : Vec SM n)
                 → ⟨ map inL δ AbsL.⊨ᵐ (mapFo inL (∃̇ φ)) ⟩♯
                 → ∥ Σ[ q ∶ SM ] ⟨ (inL q ∷ map inL δ) AbsL.⊨ᵐ (mapFo inL φ) ⟩♯ ∥♯[ ℓ ]

    private
      lookup-inL : {n : ℕ} (i : Fin n) (δ : Vec SM n) → lookup i (map inL δ) ≡ inL (lookup i δ)
      lookup-inL zero    (c ∷ δ) = refl
      lookup-inL (suc i) (c ∷ δ) = lookup-inL i δ

      tm-agree : (n : ℕ) (t : Term SM n) (δ : Vec SM n)
               → (⟦ t ⟧ᵐ δ) .fst ≡ (AbsL.⟦ mapTm inL t ⟧ᵐ (map inL δ)) .fst
      tm-agree n (con c) δ = refl
      tm-agree n (var i) δ = sym (cong (λ p → p .fst) (lookup-inL i δ))

    module Tr = SatTransfer (λ x → (x ∈ M) .fst) (λ x → (x ∈ Lset α) .fst)

    TV→elem : TarskiVaught → Elementary
    TV→elem tv = Tr.Along.agree inL
      (λ n t u δ → cong₂ _∈_ (tm-agree n t δ) (tm-agree n u δ))
      (λ n t u δ → cong₂ _≈ˢ_ (tm-agree n t δ) (tm-agree n u δ))
      tv
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Hull (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

```agda
    ∅∈Lsetα : ∅ ∈ᵗ Lset α
    ∅∈Lsetα = Lset-in α ∅ ∅ ∅∈α (∅∈𝒟ₒ ∅)

    inStg : ⟪ X ⟫ → SL
    inStg m = ⟪ X ⟫↪ m , X⊆L (⟪ X ⟫↪ m) (member X m)

    module T = TermAlgebra AbsL.𝒮M (λ p → p .fst) wL sheafSL (∅ , ∅∈Lsetα) {K = ⟪ X ⟫} inStg
    open T using ( Code; base; val; Hull; inHull )

    Hull⊆L : (x : S) → x ∈ᵗ Hull → x ∈ᵗ Lset α
    Hull⊆L x x∈H = rec♯ ((x ∈ Lset α) .fst) ((x ∈ Lset α) .snd)
      (λ t → subst (_∈ᵗ Lset α) (t .snd) ((val (t .fst)) .snd)) x∈H

    hull-member : (x : S) → x ∈ᵗ Hull → ∥ Σ[ c ∶ Code ] ((val c) .fst ≡ x) ∥♯[ ℓ ]
    hull-member x x∈H = x∈H

    val-in-Hull : (c : Code) → (val c) .fst ∈ᵗ Hull
    val-in-Hull c = inHull c

    module XInM (x : S) (x∈X : x ∈ᵗ X) where
      mx : ⟪ X ⟫
      mx = ∈-asFiber x∈X .fst

      x≡val : ⟪ X ⟫↪ mx ≡ x
      x≡val = ∈-asFiber x∈X .snd

      inM : x ∈ᵗ Hull
      inM = subst (_∈ᵗ Hull) x≡val (inHull (base mx))

    X⊆M : (x : S) → x ∈ᵗ X → x ∈ᵗ Hull
    X⊆M x x∈X = XInM.inM x x∈X
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module IsoInv (M : S) (PM : S)
  (p : S → S)
  (p∈ : (x : S) → x ∈ᵗ M → p x ∈ᵗ PM)
  (iso-fwd : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → y ∈ᵗ x → p y ∈ᵗ p x)
  (iso-bwd : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → p y ∈ᵗ p x → y ∈ᵗ x)
  (p-inj : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → p x ≡ p y → x ≡ y)
  (surj : (z : S) (z∈ : z ∈ᵗ PM) → ∥ Σ[ y ∶ S ] ((y ∈ᵗ M) × (p y ≡ z)) ∥♯[ ℓ ])
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᵗ M)

  SPM : Type (ℓ-suc ℓ)
  SPM = Σ[ x ∶ S ] (x ∈ᵗ PM)

  g : SM → SPM
  g m = p (m .fst) , p∈ (m .fst) (m .snd)

  module SemM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)) (sheafTruth SM) using ( module At )
  module SemPM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ PM) .fst)) (sheafTruth SPM) using ( module At )
  open module Mse = SemM.At SM id public renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
  open module Pse = SemPM.At SPM id public renaming ( _⊨_ to _⊨ᵖᵐ_ ; ⟦_⟧ to ⟦_⟧ᵖᵐ )

  surj' : (p' : SPM) → ∥ Σ[ q ∶ SM ] (g q ≡ p') ∥♯[ ℓ ]
  surj' (z , z∈) = map♯ (λ t → (t .fst , t .snd .fst) , Σ≡Prop (λ w → (w ∈ PM) .fst .snd) (t .snd .snd)) (surj z z∈)

  module Tr = SatTransfer (λ x → (x ∈ M) .fst) (λ x → (x ∈ PM) .fst)

  private
    lookup-g : {n : ℕ} (i : Fin n) (δ : Vec SM n) → p ((lookup i δ) .fst) ≡ (lookup i (map g δ)) .fst
    lookup-g zero    (m ∷ δ) = refl
    lookup-g (suc i) (m ∷ δ) = lookup-g i δ

    tm-agree : {n : ℕ} (t : Term SM n) (δ : Vec SM n) → p ((⟦ t ⟧ᵐ δ) .fst) ≡ (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst
    tm-agree (con m) δ = refl
    tm-agree (var i) δ = lookup-g i δ

    at∈ : (n : ℕ) (t u : Term SM n) (δ : Vec SM n) → (δ ⊨ᵐ (t ∈̇ u)) ≡ (map g δ ⊨ᵖᵐ mapFo g (t ∈̇ u))
    at∈ n t u δ = Ω♯⁺≡
      (λ h → subst (λ z → (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst ∈ᵗ z) (tm-agree u δ)
        (subst (_∈ᵗ p ((⟦ u ⟧ᵐ δ) .fst)) (tm-agree t δ)
          (iso-fwd ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .snd) ((⟦ t ⟧ᵐ δ) .snd) h)))
      (λ h → iso-bwd ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .snd) ((⟦ t ⟧ᵐ δ) .snd)
        (subst (λ z → p ((⟦ t ⟧ᵐ δ) .fst) ∈ᵗ z) (sym (tm-agree u δ))
          (subst (_∈ᵗ (⟦ mapTm g u ⟧ᵖᵐ (map g δ)) .fst) (sym (tm-agree t δ)) h)))

    at≐ : (n : ℕ) (t u : Term SM n) (δ : Vec SM n) → (δ ⊨ᵐ (t ≐ u)) ≡ (map g δ ⊨ᵖᵐ mapFo g (t ≐ u))
    at≐ n t u δ = Ω♯⁺≡
      (λ h → subst (λ z → z ≡ (⟦ mapTm g u ⟧ᵖᵐ (map g δ)) .fst) (tm-agree t δ)
        (subst (λ z → p ((⟦ t ⟧ᵐ δ) .fst) ≡ z) (tm-agree u δ) (cong p h)))
      (λ h → p-inj ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .snd) ((⟦ u ⟧ᵐ δ) .snd)
        (subst (λ z → z ≡ p ((⟦ u ⟧ᵐ δ) .fst)) (sym (tm-agree t δ))
          (subst (λ z → (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst ≡ z) (sym (tm-agree u δ)) h)))

    wit : Tr.Witness g
    wit n ψ δ h = bind♯ h λ u → map♯
      (λ v → v .fst , subst (λ z → ⟨ (z ∷ map g δ) ⊨ᵖᵐ mapFo g ψ ⟩♯) (sym (v .snd)) (u .snd))
      (surj' (u .fst))

  agree : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → (δ ⊨ᵐ φ) ≡ (map g δ ⊨ᵖᵐ mapFo g φ)
  agree = Tr.Along.agree g at∈ at≐ wit

  iso-inv : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → ⟨ δ ⊨ᵐ φ ⟩♯ → ⟨ map g δ ⊨ᵖᵐ mapFo g φ ⟩♯
  iso-inv n φ δ = subst ⟨_⟩♯ (agree n φ δ)

  iso-inv-bwd : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → ⟨ map g δ ⊨ᵖᵐ mapFo g φ ⟩♯ → ⟨ δ ⊨ᵐ φ ⟩♯
  iso-inv-bwd n φ δ = subst ⟨_⟩♯ (sym (agree n φ δ))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CollapseIso (X : S) (Xext : isExt X) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module C = Collapse X using ( module InjExt; π; πX; πX-intro; πX-member )
  module CI = C.InjExt Xext using ( iso; π-inj )

  PM : S
  PM = C.πX

  p : S → S
  p = C.π

  p∈ : (x : S) → x ∈ᵗ X → p x ∈ᵗ PM
  p∈ = C.πX-intro

  iso-fwd : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → y ∈ᵗ x → p y ∈ᵗ p x
  iso-fwd x y x∈ y∈ = CI.iso x y x∈ y∈ .fst

  iso-bwd : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → p y ∈ᵗ p x → y ∈ᵗ x
  iso-bwd x y x∈ y∈ = CI.iso x y x∈ y∈ .snd

  p-inj : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → p x ≡ p y → x ≡ y
  p-inj = CI.π-inj

  surj : (z : S) (z∈ : z ∈ᵗ PM) → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (p y ≡ z)) ∥♯[ ℓ ]
  surj = C.πX-member

  module I = IsoInv X PM p p∈ iso-fwd iso-bwd p-inj surj
    using ( SM; SPM; g; surj'; iso-inv; iso-inv-bwd; _⊨ᵐ_; _⊨ᵖᵐ_; ⟦_⟧ᵐ; ⟦_⟧ᵖᵐ )
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullElemDown (α : S) (ordα : IsOrd α)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module ASt = AtStage α ordα using ( module AbsL; module AtM; module Hull; SL )
  module H = ASt.Hull X X⊆L ∅∈α using ( module T; Hull⊆L; hull-member )

  M : S
  M = H.T.Hull

  module A = ASt.AtM M H.Hull⊆L using ( Elementary; SM; module SemM; TV→elem; inL )
  module Mse = A.SemM.At A.SM id using ( _⊨_ )

  codeOf : (q : A.SM) → ∥ Σ[ c ∶ H.T.Code ] (H.T.val c ≡ A.inL q) ∥♯[ ℓ ]
  codeOf q = map♯ (λ t → t .fst , Σ≡Prop (λ z → (z ∈ Lset α) .fst .snd) (t .snd)) (H.hull-member (q .fst) (q .snd))

  codeEnv : {n : ℕ} (δ : Vec A.SM n) → ∥ Σ[ ds ∶ Vec H.T.Code n ] (map H.T.val ds ≡ map A.inL δ) ∥♯[ ℓ ]
  codeEnv [] = ∣ [] , refl ∣♯
  codeEnv (q ∷ δ) = bind♯ (codeOf q) λ c →
    map♯ (λ ds → c .fst ∷ ds .fst , cong₂ _∷_ (c .snd) (ds .snd)) (codeEnv δ)

  inL-++ : {n m : ℕ} (δ : Vec A.SM n) (σ : Vec A.SM m) → map A.inL (δ ++ σ) ≡ map A.inL δ ++ map A.inL σ
  inL-++ [] σ = refl
  inL-++ (q ∷ δ) σ = cong (A.inL q ∷_) (inL-++ δ σ)

  tv : (n : ℕ) (ψ : Formula A.SM (suc n)) (δ : Vec A.SM n)
     → ⟨ map A.inL δ ASt.AbsL.⊨ᵐ (mapFo A.inL (∃̇ ψ)) ⟩♯
     → ∥ Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯ ∥♯[ ℓ ]
  tv n ψ δ h = bind♯ (codeEnv params) takeEnvironment
    where
    bodyFo : Formula (⊥* {ℓ}) (suc (n + countFo ψ))
    bodyFo = absFo ψ

    params : Vec A.SM (n + countFo ψ)
    params = δ ++ constantsFo ψ

    takeEnvironment : Σ[ ds ∶ Vec H.T.Code (n + countFo ψ) ] (map H.T.val ds ≡ map A.inL params)
                    → ∥ Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯ ∥♯[ ℓ ]
    takeEnvironment (ds , eds) = map♯ finish (H.T.closed _ bodyFo ds witness)
      where
      vals-env : H.T.vals ds ≡ map A.inL δ ++ map A.inL (constantsFo ψ)
      vals-env = H.T.vals≡map ds ∙ eds ∙ inL-++ δ (constantsFo ψ)

      body-path : (b : ASt.SL)
                → ((b ∷ H.T.vals ds) H.T.⊨₀ bodyFo) ≡ ((b ∷ map A.inL δ) ASt.AbsL.⊨ᵐ mapFo A.inL ψ)
      body-path b =
          cong (λ ε → ε H.T.⊨₀ bodyFo) (cong (b ∷_) vals-env)
        ∙ sym (⊨-abs ASt.AbsL.𝒮M A.inL ψ (b ∷ map A.inL δ))
        ∙ sym (⊨-map ASt.AbsL.𝒮M A.inL id ψ (b ∷ map A.inL δ))

      witness : H.T.Sat (n + countFo ψ) bodyFo (H.T.vals ds)
      witness = map♯ (λ u → u .fst , subst ⟨_⟩♯ (sym (body-path (u .fst))) (u .snd)) h

      finish : Σ[ a ∶ ASt.SL ] ((a .fst ∈ᵗ M) × ⟨ (a ∷ H.T.vals ds) H.T.⊨₀ bodyFo ⟩♯)
             → Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯
      finish (a , a∈H , ha) = q , sat
        where
        q : A.SM
        q = a .fst , a∈H
        q≡a : A.inL q ≡ a
        q≡a = Σ≡Prop (λ z → (z ∈ Lset α) .fst .snd) refl
        sat : ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯
        sat = subst (λ b → ⟨ (b ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯) (sym q≡a)
                (subst ⟨_⟩♯ (body-path a) ha)

  elem : A.Elementary
  elem = A.TV→elem tv
```

</div>
</details>

```agda
module AtP = SemV.At (⊥* {ℓ-suc ℓ}) (λ b → ⊥*-rec b) using ( _⊨_ )

_⊨ₚ_ : {n : ℕ} → Vec S n → Formula (⊥* {ℓ-suc ℓ}) n → Ω♯⁺ ℓ
_⊨ₚ_ = AtP._⊨_

embed-map : {ℓ₁ ℓ₂ : Level} {K : Type ℓ₁} {K' : Type ℓ₂} (f : K → K')
            {n : ℕ} (φ : Formula (⊥* {ℓ-suc ℓ}) n) → mapFo f (embed φ) ≡ embed φ
embed-map f φ = mapFo-comp ⊥*-rec f φ ∙ cong (λ h → mapFo h φ) (funExt (λ b → ⊥*-rec b))

opaque
  isOrdAt : Formula (⊥* {ℓ-suc ℓ}) 1
  isOrdAt =
    (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero)))))
    ∧̇ (∀̇∈ (var zero) (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))

  Δ₀-isOrdAt : Δ₀ isOrdAt
  Δ₀-isOrdAt = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Amb where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    unfolding isOrdAt
    isOrdAt-out : (x : S) → ⟨ (x ∷ []) ⊨ₚ isOrdAt ⟩♯ → IsOrd x
    isOrdAt-out x h =
        ( λ {x₁} {y} y∈x₁ x₁∈x → h .fst x₁ x₁∈x y y∈x₁ )
      , ( λ a a∈x {x₁} {y} y∈x₁ x₁∈a → h .snd a a∈x x₁ x₁∈a y y∈x₁ )

    isOrdAt-in : (x : S) → IsOrd x → ⟨ (x ∷ []) ⊨ₚ isOrdAt ⟩♯
    isOrdAt-in x o =
        ( λ a a∈x b hb → o .fst {a} {b} hb a∈x )
      , ( λ a a∈x b b∈a c hc → o .snd a a∈x {b} {c} hc b∈a )
```

</div>
</details>

```agda
isOrd-at-p : Formula (⊥* {ℓ-suc ℓ}) 3
isOrd-at-p =
    (∀̇∈ (var (suc zero)) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc (suc zero))))))
  ∧̇ (∀̇∈ (var (suc zero)) (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))

Δ₀-isOrd-at-p : Δ₀ isOrd-at-p
Δ₀-isOrd-at-p = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))

erase-Δ₀ : {m : ℕ} (φ : Formula CS.S m) (p : countFo φ ≡ 0) → Δ₀ φ → Δ₀ (Cnt.erase φ p)
erase-Δ₀ (t ∈̇ u) p δ-∈ = δ-∈
erase-Δ₀ (t ≐ u) p δ-≐ = δ-≐
erase-Δ₀ (φ ∧̇ ψ) p (δ-∧ c d) = δ-∧ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
erase-Δ₀ (φ ∨̇ ψ) p (δ-∨ c d) = δ-∨ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
erase-Δ₀ (φ ⇒̇ ψ) p (δ-⇒ c d) = δ-⇒ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
erase-Δ₀ ⊥̇ p δ-⊥ = δ-⊥
erase-Δ₀ (∀̇∈ t φ) p (δ-∀∈ c) = δ-∀∈ (erase-Δ₀ φ _ c)
erase-Δ₀ (∃̇∈ t φ) p (δ-∃∈ c) = δ-∃∈ (erase-Δ₀ φ _ c)
erase-Δ₀ (∃̇ φ) p ()
erase-Δ₀ (∀̇ φ) p ()
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullStage (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam) (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module ASt = AtStage lam ordλ using ( module AbsL; module AtM; module Hull; Ltr; SL; wL )
  module H = ASt.Hull X X⊆L ∅∈λ
    using ( module T; module XInM; Hull⊆L; X⊆M; hull-member; val-in-Hull; ∅∈Lsetα; inStg )

  M : S
  M = H.T.Hull

  module C = Collapse M using ( module InjExt; π; πX; πX-intro; πX-member; πX-trans; fixes )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Condense
    (stageIn : (δ : S) → IsOrd δ → δ ∈ᵗ C.πX → Lset δ ∈ᵗ C.πX)
    (cover : (y : S) → y ∈ᵗ M → ∥ Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (C.π y ∈ᵗ Lset γ)) ∥♯[ ℓ ])
    where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Q : S → hProp (ℓ-suc ℓ)
      Q y = ((y ∷ []) ⊨ₚ isOrdAt) .fst

      nQ : (y : S) → isNull ℓ (Q y)
      nQ y = ((y ∷ []) ⊨ₚ isOrdAt) .snd

    β : S
    β = separate (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ

    β-spec : (y : S) → (y ∈ˢ β) ≡ ((y ∈ˢ C.πX) ∧̃ ((y ∷ []) ⊨ₚ isOrdAt))
    β-spec y = Ω♯⁺≡ (separate→ (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ) (λ h → separate← (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ (h .fst) (h .snd))

    β∈πX : (δ : S) → δ ∈ᵗ β → δ ∈ᵗ C.πX
    β∈πX δ δ∈β = separate→ (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ δ∈β .fst

    β-ord : (δ : S) → δ ∈ᵗ β → IsOrd δ
    β-ord δ δ∈β = Amb.isOrdAt-out δ (separate→ (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ δ∈β .snd)

    ord∈β : (δ : S) → δ ∈ᵗ C.πX → IsOrd δ → δ ∈ᵗ β
    ord∈β δ δ∈πX oδ = separate← (Ω♯⁺Resizing→NullResizing Ω♯⁺r) C.πX Q nQ δ∈πX (Amb.isOrdAt-in δ oδ)

    β-isOrd : IsOrd β
    β-isOrd = β-trans , β-mem
      where
      β-trans : isTransV β
      β-trans {x = x} {y = z} z∈x x∈β =
        ord∈β z (C.πX-trans {x = x} {y = z} z∈x (β∈πX x x∈β)) (mem-ord {A = x} (β-ord x x∈β) z z∈x)
      β-mem : (x : S) → x ∈ᵗ β → isTransV x
      β-mem x x∈β = β-ord x x∈β .fst

    covered : (x : S) → x ∈ᵗ C.πX → ∥ Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (x ∈ᵗ Lset γ)) ∥♯[ ℓ ]
    covered x x∈πX = bind♯ (C.πX-member x x∈πX) λ t →
      map♯ (λ u → u .fst , (u .snd .fst , (u .snd .snd .fst , subst (_∈ᵗ Lset (u .fst)) (t .snd .snd) (u .snd .snd .snd))))
        (cover (t .fst) (t .snd .fst))

    β-succ : (δ : S) → δ ∈ᵗ β → ∥ Σ[ γ ∶ S ] (IsOrd γ × (δ ∈ᵗ γ) × (γ ∈ᵗ β)) ∥♯[ ℓ ]
    β-succ δ δ∈β = map♯ go (covered δ (β∈πX δ δ∈β))
      where
      go : Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (δ ∈ᵗ Lset γ)) → Σ[ γ ∶ S ] (IsOrd γ × (δ ∈ᵗ γ) × (γ ∈ᵗ β))
      go (γ , oγ , γ∈πX , δ∈Lγ) = γ , oγ , ord∈Lset→∈ γ oγ δ (β-ord δ δ∈β) δ∈Lγ , ord∈β γ γ∈πX oγ

    πX⊆Lβ : (x : S) → x ∈ᵗ C.πX → x ∈ᵗ Lset β
    πX⊆Lβ x x∈πX = rec♯ ((x ∈ Lset β) .fst) ((x ∈ Lset β) .snd)
      (λ u → Lset-mono {α = β} {β = u .fst} (ord∈β (u .fst) (u .snd .snd .fst) (u .snd .fst)) (u .snd .snd .snd))
      (covered x x∈πX)

    Lβ⊆πX : (x : S) → x ∈ᵗ Lset β → x ∈ᵗ C.πX
    Lβ⊆πX x x∈Lβ = rec♯ ((x ∈ C.πX) .fst) ((x ∈ C.πX) .snd) go (Lset-out β x x∈Lβ)
      where
      go : Σ[ δ ∶ S ] ((δ ∈ᵗ β) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → x ∈ᵗ C.πX
      go (δ , δ∈β , x∈𝒟ₒδ) = rec♯ ((x ∈ C.πX) .fst) ((x ∈ C.πX) .snd)
        (λ u → C.πX-trans {x = Lset (u .fst)} {y = x}
                 (Lset-in (u .fst) δ x (u .snd .snd .fst) x∈𝒟ₒδ)
                 (stageIn (u .fst) (u .snd .fst) (β∈πX (u .fst) (u .snd .snd .snd))))
        (β-succ δ δ∈β)

    ext : C.πX ≡ Lset β
    ext = extensionality C.πX (Lset β) πX⊆Lβ Lβ⊆πX

    condenses : Σ[ γ ∶ S ] (IsOrd γ × (C.πX ≡ Lset γ))
    condenses = β , β-isOrd , ext
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module UnionKit (α lam x : S) (ordα : IsOrd α) (ordλ : IsOrd lam)
  (α∈λ : α ∈ᵗ lam) (x⊆Lα : (z : S) → z ∈ᵗ x → z ∈ᵗ Lset α)
  (x∈Lλ : x ∈ᵗ Lset lam) (α∉ω : α ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

```agda
  X : S
  X = Lset α ∪ ⁅ x ⁆s

  x∈X : x ∈ᵗ X
  x∈X = cup-inr (Lset α) ⁅ x ⁆s x (singl← refl)

  Lα∈X : (z : S) → z ∈ᵗ Lset α → z ∈ᵗ X
  Lα∈X = cup-inl (Lset α) ⁅ x ⁆s

  sgl≡ : (z : S) → z ∈ᵗ ⁅ x ⁆s → z ≡ x
  sgl≡ = sgl-out x

  X-mem : (z : S) → z ∈ᵗ X → ∥ (z ∈ᵗ Lset α) ⊎ (z ∈ᵗ ⁅ x ⁆s) ∥♯[ ℓ ]
  X-mem = cup-out (Lset α) ⁅ x ⁆s

  X⊆Lλ : (z : S) → z ∈ᵗ X → z ∈ᵗ Lset lam
  X⊆Lλ z z∈X = rec♯ ((z ∈ Lset lam) .fst) ((z ∈ Lset lam) .snd)
    (⊎-rec (λ z∈Lα → Lset-mono {α = lam} {β = α} α∈λ z∈Lα)
           (λ z∈sgl → subst (_∈ᵗ Lset lam) (sym (sgl≡ z z∈sgl)) x∈Lλ))
    (X-mem z z∈X)

  Xtr : isTransV X
  Xtr {x = a} {y = b} b∈a a∈X = rec♯ ((b ∈ X) .fst) ((b ∈ X) .snd)
    (⊎-rec (λ a∈Lα → Lα∈X b (Lset-trans α b∈a a∈Lα))
           (λ a∈sgl → Lα∈X b (x⊆Lα b (subst (b ∈ᵗ_) (sgl≡ a a∈sgl) b∈a))))
    (X-mem a a∈X)

  one∈α : sucV ∅ ∈ᵗ α
  one∈α = rec♯ ((sucV ∅ ∈ α) .fst) ((sucV ∅ ∈ α) .snd)
    (⊎-rec (λ α∈ω → ⊥₀-rec (α∉ω α∈ω))
      (⊎-rec (λ α≡ω → subst (sucV ∅ ∈ᵗ_) (sym α≡ω) (#∈ω 1))
             (λ ω∈α → ordα .fst (#∈ω 1) ω∈α)))
    (ord-tri α ordα ω ω-ord)

  ∅∈Lset1 : ∅ ∈ᵗ Lset (sucV ∅)
  ∅∈Lset1 = subst (∅ ∈ᵗ_) (sym (Lset-suc ∅)) (∅∈𝒟ₒ ∅)

  ∅∈Lλ : ∅ ∈ᵗ Lset lam
  ∅∈Lλ = Lset-mono {α = lam} {β = α} α∈λ (Lset-mono {α = α} {β = sucV ∅} one∈α ∅∈Lset1)

  ∅∈λ : ∅ ∈ᵗ lam
  ∅∈λ = subst (_∈ᵗ lam) (rank-fix ∅ ∅-ord) (rank-Lset lam ordλ ∅ ∅∈Lλ)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullExt (α : S) (ordα : IsOrd α)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module ASt = AtStage α ordα using ( module AbsL; module AtM; module Hull; SL )
  module H = ASt.Hull X X⊆L ∅∈α using ( module T; Hull⊆L )
  module A = ASt.AtM H.T.Hull H.Hull⊆L using ( SM; inL; module SemM )
  module E = HullElemDown α ordα X X⊆L ∅∈α using ( elem )
  module Mse = A.SemM.At A.SM id using ( _⊨_ )

  M : S
  M = H.T.Hull

  Different : S → S → S → Type (ℓ-suc ℓ)
  Different x y z = ((z ∈ᵗ x) × (z ∈ᵗ y → ⊥₀)) ⊎ ((z ∈ᵗ y) × (z ∈ᵗ x → ⊥₀))

  different : (x y : S) → (x ≡ y → ⊥₀) → ∥ Σ[ z ∶ S ] Different x y z ∥♯[ ℓ ]
  different x y nxy = null→stable ∥ Σ[ z ∶ S ] Different x y z ∥♯ₚ[ ℓ ] (null∥∥♯ _) λ np →
    nxy (extensionality x y (fwd np) (bwd np))
    where
    fwd : (∥ Σ[ z ∶ S ] Different x y z ∥♯[ ℓ ] → ⊥₀) → (z : S) → z ∈ᵗ x → z ∈ᵗ y
    fwd np z zx = null→stable ((z ∈ y) .fst) ((z ∈ y) .snd) λ nzy → np ∣ z , inl (zx , nzy) ∣♯
    bwd : (∥ Σ[ z ∶ S ] Different x y z ∥♯[ ℓ ] → ⊥₀) → (z : S) → z ∈ᵗ y → z ∈ᵗ x
    bwd np z zy = null→stable ((z ∈ x) .fst) ((z ∈ x) .snd) λ nzx → np ∣ z , inr (zy , nzx) ∣♯

  φ : A.SM → A.SM → Formula A.SM 1
  φ x y = ((var zero ∈̇ con x) ∧̇ (¬̇ (var zero ∈̇ con y)))
        ∨̇ ((var zero ∈̇ con y) ∧̇ (¬̇ (var zero ∈̇ con x)))

  outer : (u v : S) (u∈M : u ∈ᵗ M) (v∈M : v ∈ᵗ M) → (z : S) → Different u v z
        → ∥ Σ[ a ∶ ASt.SL ] ⟨ (a ∷ []) ASt.AbsL.⊨ᵐ (mapFo A.inL (φ (u , u∈M) (v , v∈M))) ⟩♯ ∥♯[ ℓ ]
  outer u v u∈M v∈M z d = ∣ a , ∣ objectDifferent d ∣♯ ∣♯
    where
    objectDifferent : Different u v z
                    → ((z ∈ᵗ u) × (z ∈ᵗ v → Lift {j = ℓ-suc ℓ} ⊥₀)) ⊎ ((z ∈ᵗ v) × (z ∈ᵗ u → Lift {j = ℓ-suc ℓ} ⊥₀))
    objectDifferent (inl (zu , nzv)) = inl (zu , λ zv → lift (nzv zv))
    objectDifferent (inr (zv , nzu)) = inr (zv , λ zu → lift (nzu zu))
    z∈L : z ∈ᵗ Lset α
    z∈L = ⊎-rec (λ w → Lset-trans α (w .fst) (H.Hull⊆L u u∈M))
                (λ w → Lset-trans α (w .fst) (H.Hull⊆L v v∈M)) d
    a : ASt.SL
    a = z , z∈L

  refute : (x y : S) (x∈M : x ∈ᵗ M) (y∈M : y ∈ᵗ M)
         → (ag1 : (z : S) → z ∈ᵗ M → z ∈ᵗ x → z ∈ᵗ y)
         → (ag2 : (z : S) → z ∈ᵗ M → z ∈ᵗ y → z ∈ᵗ x)
         → (x ≡ y → ⊥₀) → ⊥₀
  refute x y x∈M y∈M ag1 ag2 nxy = absurd♯ diff (different x y nxy)
    where
    xS : A.SM
    xS = x , x∈M
    yS : A.SM
    yS = y , y∈M
    diff : Σ[ z ∶ S ] Different x y z → ⊥₀
    diff (z , d) = absurd♯ inside h
      where
      h : ⟨ [] Mse.⊨ (∃̇ (φ xS yS)) ⟩♯
      h = subst ⟨_⟩♯ (sym (E.elem 0 (∃̇ (φ xS yS)) [])) (outer x y x∈M y∈M z d)
      inside : Σ[ b ∶ A.SM ] ⟨ (b ∷ []) Mse.⊨ φ xS yS ⟩♯ → ⊥₀
      inside (b , q) = absurd♯ cases q
        where
        cases : ((b .fst ∈ᵗ x) × (b .fst ∈ᵗ y → Lift ⊥₀)) ⊎ ((b .fst ∈ᵗ y) × (b .fst ∈ᵗ x → Lift ⊥₀)) → ⊥₀
        cases (inl (bx , nby)) = lower (nby (ag1 (b .fst) (b .snd) bx))
        cases (inr (by , nbx)) = lower (nbx (ag2 (b .fst) (b .snd) by))

  hullExt : isExt M
  hullExt x y x∈M y∈M ag1 ag2 =
    null→stable ((x ≡ y) , trunc x y) (λ P d f → sep P d x y f) (refute x y x∈M y∈M ag1 ag2)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Unpack (U : S) (Utr : isTrans U) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module Ab = FOL.Absoluteness.Single 𝒮ᵥ (λ x → (x ∈ U) .fst) Utr using ( SM; abs₀; _⊨ᵐ_ )

  read : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec Ab.SM n)
       → (δ Ab.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
  read {n} {φ} dφ δ =
      Ab.abs₀ (mapΔ₀ ⊥*-rec dφ) δ
    ∙ embed-⊨ 𝒮ᵥ {K = Ab.SM} (λ p → p .fst) φ (map (λ p → p .fst) δ)
    ∙ cong (λ ι → let module I = SemV.At (⊥* {ℓ-suc ℓ}) ι in map (λ p → p .fst) δ I.⊨ φ)
           (funExt (λ b → ⊥*-rec b))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Frame (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆Lλ : (z : S) → z ∈ᵗ X → z ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( module ASt; module C; module Condense; module H; M )
  module ASt = HS.ASt using ( module AbsL; module AtM; Ltr; SL )
  module A = ASt.AtM HS.M HS.H.Hull⊆L using ( Elementary; SM; module SemM; inL )
  module HE = HullExt lam ordλ X X⊆Lλ ∅∈λ using ( hullExt )

  Mext : isExt HS.M
  Mext = HE.hullExt
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Carry (elem : A.Elementary) where
```
</summary>
<div class="submodule-fold-content">

```agda
    module CIso = CollapseIso HS.M Mext using ( module I; iso-fwd; iso-bwd )
    module TL = Unpack (Lset lam) ASt.Ltr using ( read )
    module Tπ = Unpack HS.C.πX HS.C.πX-trans using ( module Ab; read )

    member-push : (x y : S) → x ∈ᵗ HS.M → y ∈ᵗ HS.M → y ∈ᵗ x → HS.C.π y ∈ᵗ HS.C.π x
    member-push = CIso.iso-fwd

    atL : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec ASt.SL n)
        → (δ ASt.AbsL.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atL dφ δ = TL.read dφ δ

    atπ : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec Tπ.Ab.SM n)
        → (δ Tπ.Ab.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atπ dφ δ = Tπ.read dφ δ

    atM : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
        → (δ CIso.I.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atM {n} {φ} dφ δ =
        elem n (embed φ) δ
      ∙ cong (λ ψ → map A.inL δ ASt.AbsL.⊨ᵐ ψ) (embed-map A.inL φ)
      ∙ atL dφ (map A.inL δ)
      ∙ cong (λ γ → γ ⊨ₚ φ) (map-inL-fst δ)
      where
      map-inL-fst : {m : ℕ} (γ : Vec A.SM m) → map (λ p → p .fst) (map A.inL γ) ≡ map (λ p → p .fst) γ
      map-inL-fst [] = refl
      map-inL-fst (q ∷ γ) = cong (q .fst ∷_) (map-inL-fst γ)

    push : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
         → ⟨ map (λ p → p .fst) δ ⊨ₚ φ ⟩♯ → ⟨ map (λ p → p .fst) (map CIso.I.g δ) ⊨ₚ φ ⟩♯
    push {n} {φ} dφ δ h =
      subst ⟨_⟩♯ (atπ dφ (map CIso.I.g δ))
        (subst (λ ψ → ⟨ map CIso.I.g δ CIso.I.⊨ᵖᵐ ψ ⟩♯) (embed-map CIso.I.g φ)
          (CIso.I.iso-inv n (embed φ) δ (subst ⟨_⟩♯ (sym (atM dφ δ)) h)))

    pull : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
         → ⟨ map (λ p → p .fst) (map CIso.I.g δ) ⊨ₚ φ ⟩♯ → ⟨ map (λ p → p .fst) δ ⊨ₚ φ ⟩♯
    pull {n} {φ} dφ δ h =
      subst ⟨_⟩♯ (atM dφ δ)
        (CIso.I.iso-inv-bwd n (embed φ) δ
          (subst (λ ψ → ⟨ map CIso.I.g δ CIso.I.⊨ᵖᵐ ψ ⟩♯) (sym (embed-map CIso.I.g φ))
            (subst ⟨_⟩♯ (sym (atπ dφ (map CIso.I.g δ))) h)))
```

</div>
</details>

</div>
</details>

