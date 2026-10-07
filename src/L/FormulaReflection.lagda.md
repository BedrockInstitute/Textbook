```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Reflection for an arbitrary formula
<!--zh-->
# 任意公式的反射
<!--ja-->
# 任意の論理式に対する反映
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter proves reflection for an arbitrary formula: for any formula and any ordinal, `mkReflect`{.Agda} produces a larger ordinal such that, for parameters lying in the corresponding stage, the formula holds in the constructible universe exactly when its relativization to that stage holds. The stage is built by combining the existential reflection step for every quantifier of the formula. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明任意公式的反射：对任意公式和任意序数，`mkReflect`{.Agda} 给出一个更大的序数，使得对落在相应层中的参数，该公式在可构造宇宙中成立，当且仅当它相对化到该层后成立。这一层由公式中每个量词的存在反射步骤合并而成。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は任意の論理式に対する反映を証明する。任意の論理式と任意の順序数に対して、`mkReflect`{.Agda} はより大きい順序数を与え、対応する段階にあるパラメータについて、その論理式が構成可能宇宙で成り立つことは、その段階への相対化が成り立つことと同値になる。この段階は、論理式の各量化子に対する存在反映の手順を組み合わせて作られる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.FormulaReflection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; ⟨_⟩♯; hProp♯≡; ∣_∣♯; rec♯; map♯; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantBounding using ( BoundedTm; BoundedFo )
open import FOL.Manipulation.Relativization using ( relativize; module Correct )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( ∅ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-trans )
open import L.Ordinal {ℓ} Ωr using ( ∅-ord; bound2 )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Separation {ℓ} Ωr using ( Below′; liftFoTo; mkBoundedFo )
open import L.ExistentialReflection {ℓ} Ωr
  using ( Below; LsetEnv; pickStage; ClosedFor; module Ladder; module Single )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( null→stable )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )

module Cor (β : V♯) (oβ : IsOrd β) = Correct 𝒮ʟ id (LsetS β oβ)
```

```agda
Answers : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) (τ : V♯) → Type (ℓ-suc ℓ)
Answers (t ∈̇ u)  σ oσ τ = ⊤*
Answers (t ≐ u)  σ oσ τ = ⊤*
Answers (φ ∧̇ ψ)  σ oσ τ = Answers φ σ oσ τ × Answers ψ σ oσ τ
Answers (φ ∨̇ ψ)  σ oσ τ = Answers φ σ oσ τ × Answers ψ σ oσ τ
Answers (φ ⇒̇ ψ)  σ oσ τ = Answers φ σ oσ τ × Answers ψ σ oσ τ
Answers ⊥̇        σ oσ τ = ⊤*
Answers (∃̇ φ)    σ oσ τ = (Single.Fstep φ σ oσ ∈ᵗ τ) × Answers φ σ oσ τ
Answers (∀̇ φ)    σ oσ τ = (Single.Fstep (¬̇ φ) σ oσ ∈ᵗ τ) × Answers φ σ oσ τ
Answers (∀̇∈ t φ) σ oσ τ = Answers φ σ oσ τ
Answers (∃̇∈ t φ) σ oσ τ = Answers φ σ oσ τ

Answers-mono : {τ τ' : V♯} → τ ∈ᵗ τ' → IsOrd τ'
             → ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ)
             → Answers φ σ oσ τ → Answers φ σ oσ τ'
Answers-mono h o (t ∈̇ u)  σ oσ _       = tt*
Answers-mono h o (t ≐ u)  σ oσ _       = tt*
Answers-mono h o (φ ∧̇ ψ)  σ oσ (a , b) =
  Answers-mono h o φ σ oσ a , Answers-mono h o ψ σ oσ b
Answers-mono h o (φ ∨̇ ψ)  σ oσ (a , b) =
  Answers-mono h o φ σ oσ a , Answers-mono h o ψ σ oσ b
Answers-mono h o (φ ⇒̇ ψ)  σ oσ (a , b) =
  Answers-mono h o φ σ oσ a , Answers-mono h o ψ σ oσ b
Answers-mono h o ⊥̇        σ oσ _       = tt*
Answers-mono {τ} h o (∃̇ φ) σ oσ (F , a) =
  o .fst {x = τ} {y = Single.Fstep φ σ oσ} F h , Answers-mono h o φ σ oσ a
Answers-mono {τ} h o (∀̇ φ) σ oσ (F , a) =
  o .fst {x = τ} {y = Single.Fstep (¬̇ φ) σ oσ} F h , Answers-mono h o φ σ oσ a
Answers-mono h o (∀̇∈ t φ) σ oσ a       = Answers-mono h o φ σ oσ a
Answers-mono h o (∃̇∈ t φ) σ oσ a       = Answers-mono h o φ σ oσ a
```

```agda
private
  Box : (σ : V♯) (P : V♯ → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
  Box σ P = Σ[ τ ∶ V♯ ] (IsOrd τ × (σ ∈ᵗ τ) × P τ)

  Raise : (P : V♯ → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
  Raise P = {τ τ' : V♯} → τ ∈ᵗ τ' → IsOrd τ' → P τ → P τ'

  unitBox : (σ : V♯) (oσ : IsOrd σ) → Box σ (λ _ → ⊤*)
  unitBox σ oσ = b .fst , (b .snd .fst , (b .snd .snd .fst , tt*))
    where
    b : Σ[ β ∶ V♯ ] (IsOrd β × (σ ∈ᵗ β) × (σ ∈ᵗ β))
    b = bound2 σ σ oσ oσ

  joinBox : {σ : V♯} {P Q : V♯ → Type (ℓ-suc ℓ)} → Raise P → Raise Q
          → Box σ P → Box σ Q → Box σ (λ τ → P τ × Q τ)
  joinBox {σ} rP rQ (τ₁ , (o₁ , (s₁ , p))) (τ₂ , (o₂ , (_ , q))) =
    b .fst
    , ( ob
      , ( ob .fst {x = τ₁} {y = σ} s₁ (b .snd .snd .fst)
        , ( rP (b .snd .snd .fst) ob p , rQ (b .snd .snd .snd) ob q ) ) )
    where
    b : Σ[ β ∶ V♯ ] (IsOrd β × (τ₁ ∈ᵗ β) × (τ₂ ∈ᵗ β))
    b  = bound2 τ₁ τ₂ o₁ o₂
    ob : IsOrd (b .fst)
    ob = b .snd .fst

  addBox : {σ : V♯} {P : V♯ → Type (ℓ-suc ℓ)} → Raise P
         → (F : V♯) → IsOrd F → Box σ P → Box σ (λ τ → (F ∈ᵗ τ) × P τ)
  addBox {σ} rP F oF (τ , (oτ , (s , p))) =
    b .fst
    , ( ob
      , ( ob .fst {x = τ} {y = σ} s (b .snd .snd .snd)
        , ( b .snd .snd .fst , rP (b .snd .snd .snd) ob p ) ) )
    where
    b : Σ[ β ∶ V♯ ] (IsOrd β × (F ∈ᵗ β) × (τ ∈ᵗ β))
    b  = bound2 F τ oF oτ
    ob : IsOrd (b .fst)
    ob = b .snd .fst

  raiseAns : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) → Raise (Answers φ σ oσ)
  raiseAns φ σ oσ h o = Answers-mono h o φ σ oσ

gstep : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) → Box σ (Answers φ σ oσ)
gstep (t ∈̇ u)  σ oσ = unitBox σ oσ
gstep (t ≐ u)  σ oσ = unitBox σ oσ
gstep (φ ∧̇ ψ)  σ oσ = joinBox (raiseAns φ σ oσ) (raiseAns ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
gstep (φ ∨̇ ψ)  σ oσ = joinBox (raiseAns φ σ oσ) (raiseAns ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
gstep (φ ⇒̇ ψ)  σ oσ = joinBox (raiseAns φ σ oσ) (raiseAns ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
gstep ⊥̇        σ oσ = unitBox σ oσ
gstep (∃̇ φ)    σ oσ = addBox (raiseAns φ σ oσ)
                        (Single.Fstep φ σ oσ) (Single.Fstep-ord φ σ oσ)
                        (gstep φ σ oσ)
gstep (∀̇ φ)    σ oσ = addBox (raiseAns φ σ oσ)
                        (Single.Fstep (¬̇ φ) σ oσ) (Single.Fstep-ord (¬̇ φ) σ oσ)
                        (gstep φ σ oσ)
gstep (∀̇∈ t φ) σ oσ = gstep φ σ oσ
gstep (∃̇∈ t φ) σ oσ = gstep φ σ oσ
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Mk {n : ℕ} (φ₀ : Formula S n) (κ : V♯) (oκ : IsOrd κ)
          (bdd : BoundedFo (Below′ κ) φ₀) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    jstep : (σ : V♯) (oσ : IsOrd σ) → Box σ (λ τ → (κ ∈ᵗ τ) × Answers φ₀ σ oσ τ)
    jstep σ oσ = addBox (raiseAns φ₀ σ oσ) κ oκ (gstep φ₀ σ oσ)

  Gₙ : ℕ → V♯
  Gₙ-ord : (N : ℕ) → IsOrd (Gₙ N)
  Gₙ 0           = ∅
  Gₙ (suc N)     = jstep (Gₙ N) (Gₙ-ord N) .fst
  Gₙ-ord 0       = ∅-ord
  Gₙ-ord (suc N) = jstep (Gₙ N) (Gₙ-ord N) .snd .fst

  Gₙ-step : (N : ℕ) → Gₙ N ∈ᵗ Gₙ (suc N)
  Gₙ-step N = jstep (Gₙ N) (Gₙ-ord N) .snd .snd .fst

  module Lad = Ladder Gₙ Gₙ-ord Gₙ-step

  β : V♯
  β = Lad.top

  oβ : IsOrd β
  oβ = Lad.top-ord

  κ∈β : κ ∈ᵗ β
  κ∈β = oβ .fst {x = Gₙ 1} {y = κ} (jstep ∅ ∅-ord .snd .snd .snd .fst) (Lad.G∈top 1)

  answersAt : (N : ℕ) → Answers φ₀ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N))
  answersAt N = jstep (Gₙ N) (Gₙ-ord N) .snd .snd .snd .snd

  private
    closureOf : {k : ℕ} (ψ : Formula S (suc k))
              → ((N : ℕ) → Single.Fstep ψ (Gₙ N) (Gₙ-ord N) ∈ᵗ Gₙ (suc N))
              → ClosedFor β ψ
    closureOf ψ lands = Lad.closure ψ
      (λ N ms → Gₙ-ord (suc N) .fst
                  {x = Single.Fstep ψ (Gₙ N) (Gₙ-ord N)}
                  {y = pickStage ψ (LsetEnv (Gₙ N) (Gₙ-ord N) ms)}
                  (Single.pickLand ψ (Gₙ N) (Gₙ-ord N) ms) (lands N))

  open Cor β oβ using ( _⊨ᴬ_; relativize-correct )

  private
    transβ : {x y : V♯} → x ∈ᵗ y → y ∈ᵗ Lset β → x ∈ᵗ Lset β
    transβ = Lset-trans β

    lookupInLayer : ∀ {m} (i : Fin m) (γ : Vec S m) → Below β γ
                  → (lookup i γ) .fst ∈ᵗ Lset β
    lookupInLayer zero    (a ∷ γ) (ha , _)  = ha
    lookupInLayer (suc i) (a ∷ γ) (_  , hγ) = lookupInLayer i γ hγ

    tmInLayer : ∀ {m} (t : Term S m) (γ : Vec S m) → Below β γ
              → BoundedTm (Below′ β) t → (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tmInLayer (con c) γ _  h = h
    tmInLayer (var i) γ bγ _ = lookupInLayer i γ bγ
```

```agda
  reflectFo : ∀ {m} (χ : Formula S m)
            → ((N : ℕ) → Answers χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
            → BoundedFo (Below′ β) χ
            → (γ : Vec S m) → Below β γ → (γ ⊨ χ) ≡ (γ ⊨ᴬ χ)

  private
    reflect∃ : ∀ {m} (χ : Formula S (suc m)) → ClosedFor β χ
             → ((N : ℕ) → Answers χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
             → BoundedFo (Below′ β) χ
             → (γ : Vec S m) → Below β γ → (γ ⊨ (∃̇ χ)) ≡ (γ ⊨ᴬ (∃̇ χ))
    reflect∃ χ cl an bd γ bγ = hProp♯≡ fwd bwd
      where
      fwd : ⟨ γ ⊨ (∃̇ χ) ⟩♯ → ⟨ γ ⊨ᴬ (∃̇ χ) ⟩♯
      fwd ex = map♯
        (λ t → t .fst , (t .snd .fst
             , subst ⟨_⟩♯ (reflectFo χ an bd (t .fst ∷ γ) (t .snd .fst , bγ)) (t .snd .snd)))
        (cl γ bγ ex)
      bwd : ⟨ γ ⊨ᴬ (∃̇ χ) ⟩♯ → ⟨ γ ⊨ (∃̇ χ) ⟩♯
      bwd = map♯
        (λ t → t .fst
             , subst ⟨_⟩♯ (sym (reflectFo χ an bd (t .fst ∷ γ) (t .snd .fst , bγ))) (t .snd .snd))

    reflect∀ : ∀ {m} (χ : Formula S (suc m)) → ClosedFor β (¬̇ χ)
             → ((N : ℕ) → Answers χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
             → BoundedFo (Below′ β) χ
             → (γ : Vec S m) → Below β γ → (γ ⊨ (∀̇ χ)) ≡ (γ ⊨ᴬ (∀̇ χ))
    reflect∀ χ cl an bd γ bγ = hProp♯≡ fwd bwd
      where
      fwd : ⟨ γ ⊨ (∀̇ χ) ⟩♯ → ⟨ γ ⊨ᴬ (∀̇ χ) ⟩♯
      fwd h x x∈A = subst ⟨_⟩♯ (reflectFo χ an bd (x ∷ γ) (x∈A , bγ)) (h x)
      bwd : ⟨ γ ⊨ᴬ (∀̇ χ) ⟩♯ → ⟨ γ ⊨ (∀̇ χ) ⟩♯
      bwd H x = null→stable (((x ∷ γ) ⊨ χ) .fst) (((x ∷ γ) ⊨ χ) .snd) λ nsat →
        rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) collide
          (cl γ bγ ∣ x , (λ sat → lift (nsat sat)) ∣♯) .lower
        where
        collide : Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset β) × ⟨ (q ∷ γ) ⊨ (¬̇ χ) ⟩♯) → ⟨ ⊥ {ℓ-zero} ⟩
        collide (q , (fq∈ , refute)) = lift (lower (refute (subst ⟨_⟩♯
          (sym (reflectFo χ an bd (q ∷ γ) (fq∈ , bγ))) (H q fq∈))))

  reflectFo (t ∈̇ u)  an bd γ bγ = refl
  reflectFo (t ≐ u)  an bd γ bγ = refl
  reflectFo (χ ∧̇ ψ)  an bd γ bγ =
    cong₂ _∧̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
  reflectFo (χ ∨̇ ψ)  an bd γ bγ =
    cong₂ _∨̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
  reflectFo (χ ⇒̇ ψ)  an bd γ bγ =
    cong₂ _⇒̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
  reflectFo ⊥̇        an bd γ bγ = refl
  reflectFo (∃̇ χ)    an bd γ bγ =
    reflect∃ χ (closureOf χ (λ N → an N .fst)) (λ N → an N .snd) bd γ bγ
  reflectFo (∀̇ χ)    an bd γ bγ =
    reflect∀ χ (closureOf (¬̇ χ) (λ N → an N .fst)) (λ N → an N .snd) bd γ bγ
  reflectFo (∀̇∈ t χ) an bd γ bγ = hProp♯≡ fwd bwd
    where
    tInβ : (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tInβ = tmInLayer t γ bγ (bd .fst)
    fwd : ⟨ γ ⊨ (∀̇∈ t χ) ⟩♯ → ⟨ γ ⊨ᴬ (∀̇∈ t χ) ⟩♯
    fwd h x x∈t = subst ⟨_⟩♯
      (reflectFo χ an (bd .snd) (x ∷ γ) (transβ x∈t tInβ , bγ)) (h x x∈t)
    bwd : ⟨ γ ⊨ᴬ (∀̇∈ t χ) ⟩♯ → ⟨ γ ⊨ (∀̇∈ t χ) ⟩♯
    bwd h x x∈t = subst ⟨_⟩♯
      (sym (reflectFo χ an (bd .snd) (x ∷ γ) (transβ x∈t tInβ , bγ))) (h x x∈t)
  reflectFo (∃̇∈ t χ) an bd γ bγ = hProp♯≡ fwd bwd
    where
    tInβ : (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tInβ = tmInLayer t γ bγ (bd .fst)
    fwd : ⟨ γ ⊨ (∃̇∈ t χ) ⟩♯ → ⟨ γ ⊨ᴬ (∃̇∈ t χ) ⟩♯
    fwd = map♯ (λ u → u .fst , (u .snd .fst , subst ⟨_⟩♯
      (reflectFo χ an (bd .snd) (u .fst ∷ γ) (transβ (u .snd .fst) tInβ , bγ)) (u .snd .snd)))
    bwd : ⟨ γ ⊨ᴬ (∃̇∈ t χ) ⟩♯ → ⟨ γ ⊨ (∃̇∈ t χ) ⟩♯
    bwd = map♯ (λ u → u .fst , (u .snd .fst , subst ⟨_⟩♯
      (sym (reflectFo χ an (bd .snd) (u .fst ∷ γ) (transβ (u .snd .fst) tInβ , bγ))) (u .snd .snd)))

  reflectRel : (γ : Vec S n) → Below β γ
             → (γ ⊨ φ₀) ≡ (γ ⊨ relativize (LsetS β oβ) φ₀)
  reflectRel γ bγ =
    reflectFo φ₀ answersAt (liftFoTo κ∈β φ₀ bdd) γ bγ
    ∙ sym (relativize-correct φ₀ γ)
```

</div>
</details>

```agda
opaque
  mkReflect : ∀ {n} (φ : Formula S n) (δ : V♯) → IsOrd δ
            → Σ[ β ∶ V♯ ] Σ[ oβ ∶ IsOrd β ]
                ((δ ∈ᵗ β)
                 × ((γ : Vec S n) → Below β γ
                    → (γ ⊨ φ) ≡ (γ ⊨ relativize (LsetS β oβ) φ)))
  mkReflect φ δ oδ = M.β , (M.oβ , (δ∈β , M.reflectRel))
    where
    bdd : Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (Below′ σ) φ)
    bdd = mkBoundedFo φ
    b : Σ[ τ ∶ V♯ ] (IsOrd τ × (bdd .fst ∈ᵗ τ) × (δ ∈ᵗ τ))
    b = bound2 (bdd .fst) δ (bdd .snd .fst) oδ
    module M = Mk φ (b .fst) (b .snd .fst)
                  (liftFoTo (b .snd .snd .fst) φ (bdd .snd .snd))
    δ∈β : δ ∈ᵗ M.β
    δ∈β = M.oβ .fst {x = b .fst} {y = δ} (b .snd .snd .snd) M.κ∈β
```
