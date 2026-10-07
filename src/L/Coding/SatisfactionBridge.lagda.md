```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# From recursive satisfaction to internal satisfaction
<!--zh-->
# 从递归满足到内部满足
<!--ja-->
# 再帰的充足から内部充足へ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves by induction on the formula, in ten cases, that an environment belongs to `Sat`{.Agda} exactly when the corresponding assignment satisfies the formula in the structure whose elements are the members of the base set (`Sat-spec`{.Agda}). As a consequence the sets `Sat`{.Agda} cut out exactly the definable subsets of the base set (`defSet-Sat`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对公式作归纳，分十种情形证明：一个环境属于 `Sat`{.Agda}，当且仅当相应的赋值在以基集的成员为元素的结构中满足该公式 (`Sat-spec`{.Agda})。由此，集合 `Sat`{.Agda} 恰好截出基集的可定义子集 (`defSet-Sat`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は論理式に関する帰納法により、十の場合に分けて、環境が `Sat`{.Agda} に属することは、対応する割当てが、基底集合の要素を要素とする構造で論理式を充足することとちょうど同値であると証明する (`Sat-spec`{.Agda})。その帰結として、集合 `Sat`{.Agda} は基底集合の定義可能部分集合をちょうど切り出す (`defSet-Sat`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.SatisfactionBridge {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula
        ; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Coding.Environment {ℓ} Ωr using ( env; cons; lookup-spec )
open import L.Coding.Expressions {ℓ} Ωr using ( consAtL; consAtL-adequate )
open import L.Coding.EnvironmentSet {ℓ} Ωr
  using ( Ix; envS; envSet; envSet-in; envSet-out )
open import L.Coding.Satisfaction {ℓ} Ωr
  using ( tmIs; tmIs-var-in; tmIs-var-out; cond; Sat; Sat-mem
        ; cond∈-in; cond∈-out; cond≐-in; cond≐-out
        ; cond∃-in; cond∃-out; cond∀-in; cond∀-out
        ; cond∃∈-in; cond∃∈-out; cond∀∈-in; cond∀∈-out )
```

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  PathΩ : V♯ → V♯ → Ω♯ ℓ
  PathΩ x y = Path♯ x y , nullPath x y
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module DB = DefOf (B .fst)
  module SemB = FOL.Semantics DB.𝒮M (sheafTruth DB.SM)
  open SemB.At DB.SM id using () renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )

  intoL : DB.SM → S
  intoL x = x .fst , isL-trans {x = B .fst} {y = x .fst} (x .snd) (B .snd)

  asConst : ⟪ B .fst ⟫ → S
  asConst m = intoL (DB.ι m)
```

```agda
  values : ∀ {n} → Vec DB.SM n → Fin n → V♯
  values δ i = (lookup i δ) .fst

  graph : ∀ {n} → Vec DB.SM n → V♯
  graph δ = env (values δ)

  private
    cons-values : ∀ {n} (x : DB.SM) (δ : Vec DB.SM n)
                → cons (x .fst) (values δ) ≡ values (x ∷ δ)
    cons-values x δ = funExt (λ { zero → refl ; (suc i) → refl })

    index : ∀ {n} (δ : Vec DB.SM n) → Ix B n
    index δ i = ∈-asFiber {z = values δ i} {v = B .fst} ((lookup i δ) .snd) .fst

    index-eq : ∀ {n} (δ : Vec DB.SM n) (i : Fin n)
             → ⟪ B .fst ⟫↪ (index δ i) ≡ values δ i
    index-eq δ i = ∈-asFiber {z = values δ i} {v = B .fst} ((lookup i δ) .snd) .snd

  envFor : ∀ {n} → Vec DB.SM n → S
  envFor δ = envS B (index δ)

  envFor-graph : ∀ {n} (δ : Vec DB.SM n) → (envFor δ) .fst ≡ graph δ
  envFor-graph δ = cong env (funExt (index-eq δ))

  graph-envSet : ∀ {n} (δ : Vec DB.SM n) (z : S)
               → z .fst ≡ graph δ → ⟨ z ∈ˢ envSet B n ⟩♯
  graph-envSet {n} δ z q = subst (λ w → w ∈ᵗ (envSet B n) .fst)
    (envFor-graph δ ∙ sym q) (envSet-in B (index δ))

  Sat-cond : ∀ {n} (φ : Formula S n) (δ : Vec DB.SM n) (z : S)
           → z .fst ≡ graph δ
           → (z ∈ˢ Sat B φ) ≡ ((z ∷ []) ⊨ cond B φ)
  Sat-cond φ δ z q =
    Sat-mem B φ z ∙ hProp♯≡ (λ p → p .snd) (λ h → graph-envSet δ z q , h)
```

```agda
  tmIs-out : ∀ {n k} (t : Term DB.SM n) (δ : Vec DB.SM n) (γ : Vec S k) (vi ei : Fin k)
           → (lookup ei γ) .fst ≡ graph δ
           → ⟨ γ ⊨ tmIs (mapTm intoL t) vi ei ⟩♯
           → (lookup vi γ) .fst ≡ (⟦ t ⟧ᴮ δ) .fst
  tmIs-out (con c) δ γ vi ei qe h = h
  tmIs-out (var i) δ γ vi ei qe h =
    subst ⟨_⟩♯ (lookup-spec (values δ) i ((lookup vi γ) .fst))
      (subst (λ w → pr (# (toℕ i)) ((lookup vi γ) .fst) ∈ᵗ w) qe
        (tmIs-var-out i γ vi ei h))

  tmIs-in : ∀ {n k} (t : Term DB.SM n) (δ : Vec DB.SM n) (γ : Vec S k) (vi ei : Fin k)
          → (lookup ei γ) .fst ≡ graph δ
          → (lookup vi γ) .fst ≡ (⟦ t ⟧ᴮ δ) .fst
          → ⟨ γ ⊨ tmIs (mapTm intoL t) vi ei ⟩♯
  tmIs-in (con c) δ γ vi ei qe q = q
  tmIs-in (var i) δ γ vi ei qe q = tmIs-var-in i γ vi ei
    (subst (λ w → pr (# (toℕ i)) ((lookup vi γ) .fst) ∈ᵗ w) (sym qe)
      (subst ⟨_⟩♯ (sym (lookup-spec (values δ) i ((lookup vi γ) .fst))) q))

  consAtL-out : ∀ {n k} (δ : Vec DB.SM n) (x : DB.SM) (γ : Vec S k) (ei mi di : Fin k)
              → (lookup di γ) .fst ≡ graph δ
              → (lookup mi γ) .fst ≡ x .fst
              → ⟨ γ ⊨ consAtL ei mi di ⟩♯
              → (lookup ei γ) .fst ≡ graph (x ∷ δ)
  consAtL-out δ x γ ei mi di qd qm h =
      subst ⟨_⟩♯ (consAtL-adequate ei mi di γ (values δ) qd) h
    ∙ cong env (cong (λ w → cons w (values δ)) qm ∙ cons-values x δ)

  consAtL-in : ∀ {n k} (δ : Vec DB.SM n) (x : DB.SM) (γ : Vec S k) (ei mi di : Fin k)
             → (lookup di γ) .fst ≡ graph δ
             → (lookup mi γ) .fst ≡ x .fst
             → (lookup ei γ) .fst ≡ graph (x ∷ δ)
             → ⟨ γ ⊨ consAtL ei mi di ⟩♯
  consAtL-in δ x γ ei mi di qd qm q =
    subst ⟨_⟩♯ (sym (consAtL-adequate ei mi di γ (values δ) qd))
      (q ∙ sym (cong env (cong (λ w → cons w (values δ)) qm ∙ cons-values x δ)))
```

```agda
  Adequate : ∀ {n} → Formula DB.SM n → Type (ℓ-suc (ℓ-suc ℓ))
  Adequate {n} φ = (δ : Vec DB.SM n) (z : S) → z .fst ≡ graph δ
                 → (z ∈ˢ Sat B (mapFo intoL φ)) ≡ (δ ⊨ᴮ φ)

  step⊥ : ∀ {n} → Adequate {n} ⊥̇
  step⊥ δ z q = Sat-cond ⊥̇ δ z q

  step∧ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ∧̇ b)
  step∧ a b ia ib δ z q = Sat-cond (mapFo intoL (a ∧̇ b)) δ z q
    ∙ cong₂ _∧̃_ (ia δ z q) (ib δ z q)

  step∨ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ∨̇ b)
  step∨ a b ia ib δ z q = Sat-cond (mapFo intoL (a ∨̇ b)) δ z q
    ∙ cong₂ _∨̃_ (ia δ z q) (ib δ z q)

  step⇒ : ∀ {n} (a b : Formula DB.SM n)
        → Adequate a → Adequate b → Adequate (a ⇒̇ b)
  step⇒ a b ia ib δ z q = Sat-cond (mapFo intoL (a ⇒̇ b)) δ z q
    ∙ cong₂ _⇒̃_ (ia δ z q) (ib δ z q)

  step∈ : ∀ {n} (t u : Term DB.SM n) → Adequate (t ∈̇ u)
  step∈ t u δ z q = Sat-cond (mapFo intoL (t ∈̇ u)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
    U = ⟦ u ⟧ᴮ δ

    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ∈̇ u)) ⟩♯ → T .fst ∈ᵗ U .fst
    fwd h = recΩ (T .fst ∈ U .fst)
      (λ { (v , (w , (ht , (hu , r)))) → subst2 (λ p s → p ∈ᵗ s)
        (tmIs-out t δ (w ∷ v ∷ z ∷ []) (suc zero) (suc (suc zero)) q ht)
        (tmIs-out u δ (w ∷ v ∷ z ∷ []) zero (suc (suc zero)) q hu)
        r })
      (cond∈-out B (mapTm intoL t) (mapTm intoL u) z h)

    bwd : T .fst ∈ᵗ U .fst → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ∈̇ u)) ⟩♯
    bwd r = cond∈-in B (mapTm intoL t) (mapTm intoL u) z
      ∣ intoL T , (intoL U
      , ( tmIs-in t δ (intoL U ∷ intoL T ∷ z ∷ []) (suc zero) (suc (suc zero)) q refl
        , ( tmIs-in u δ (intoL U ∷ intoL T ∷ z ∷ []) zero (suc (suc zero)) q refl
          , r ))) ∣♯

  step≐ : ∀ {n} (t u : Term DB.SM n) → Adequate (t ≐ u)
  step≐ t u δ z q = Sat-cond (mapFo intoL (t ≐ u)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ
    U = ⟦ u ⟧ᴮ δ

    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ≐ u)) ⟩♯ → T .fst ≡ U .fst
    fwd h = recΩ (PathΩ (T .fst) (U .fst))
      (λ { (v , (w , (ht , (hu , r)))) →
          sym (tmIs-out t δ (w ∷ v ∷ z ∷ []) (suc zero) (suc (suc zero)) q ht)
        ∙ r
        ∙ tmIs-out u δ (w ∷ v ∷ z ∷ []) zero (suc (suc zero)) q hu })
      (cond≐-out B (mapTm intoL t) (mapTm intoL u) z h)

    bwd : T .fst ≡ U .fst → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (t ≐ u)) ⟩♯
    bwd r = cond≐-in B (mapTm intoL t) (mapTm intoL u) z
      ∣ intoL T , (intoL U
      , ( tmIs-in t δ (intoL U ∷ intoL T ∷ z ∷ []) (suc zero) (suc (suc zero)) q refl
        , ( tmIs-in u δ (intoL U ∷ intoL T ∷ z ∷ []) zero (suc (suc zero)) q refl
          , r ))) ∣♯

  step∃ : ∀ {n} (a : Formula DB.SM (suc n)) → Adequate a → Adequate (∃̇ a)
  step∃ a ia δ z q = Sat-cond (mapFo intoL (∃̇ a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇ a)) ⟩♯ → ⟨ δ ⊨ᴮ (∃̇ a) ⟩♯
    fwd h = bind♯ (cond∃-out B (mapFo intoL a) z h)
      (λ { (x , (x∈B , (e , (hc , he)))) → ∣ (x .fst , x∈B)
         , subst ⟨_⟩♯ (ia ((x .fst , x∈B) ∷ δ) e
             (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ z ∷ [])
               zero (suc zero) (suc (suc zero)) q refl hc)) he ∣♯ })

    bwd : ⟨ δ ⊨ᴮ (∃̇ a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇ a)) ⟩♯
    bwd h = cond∃-in B (mapFo intoL a) z (map♯
      (λ { (x , ha) → intoL x , (x .snd , (envFor (x ∷ δ)
         , ( consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ z ∷ [])
               zero (suc zero) (suc (suc zero)) q refl (envFor-graph (x ∷ δ))
           , subst ⟨_⟩♯ (sym (ia (x ∷ δ) (envFor (x ∷ δ))
               (envFor-graph (x ∷ δ)))) ha ))) })
      h)

  step∀ : ∀ {n} (a : Formula DB.SM (suc n)) → Adequate a → Adequate (∀̇ a)
  step∀ a ia δ z q = Sat-cond (mapFo intoL (∀̇ a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇ a)) ⟩♯ → ⟨ δ ⊨ᴮ (∀̇ a) ⟩♯
    fwd h x = subst ⟨_⟩♯ (ia (x ∷ δ) (envFor (x ∷ δ)) (envFor-graph (x ∷ δ)))
      (cond∀-out B (mapFo intoL a) z h (intoL x) (envFor (x ∷ δ)) (x .snd)
        (consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ z ∷ [])
          zero (suc zero) (suc (suc zero)) q refl (envFor-graph (x ∷ δ))))

    bwd : ⟨ δ ⊨ᴮ (∀̇ a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇ a)) ⟩♯
    bwd k = cond∀-in B (mapFo intoL a) z
      (λ x e x∈B hc → subst ⟨_⟩♯
        (sym (ia ((x .fst , x∈B) ∷ δ) e
          (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ z ∷ [])
            zero (suc zero) (suc (suc zero)) q refl hc)))
        (k (x .fst , x∈B)))

  step∃∈ : ∀ {n} (t : Term DB.SM n) (a : Formula DB.SM (suc n))
         → Adequate a → Adequate (∃̇∈ t a)
  step∃∈ t a ia δ z q = Sat-cond (mapFo intoL (∃̇∈ t a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ

    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇∈ t a)) ⟩♯ → ⟨ δ ⊨ᴮ (∃̇∈ t a) ⟩♯
    fwd h = bind♯ (cond∃∈-out B (mapTm intoL t) (mapFo intoL a) z h)
      (λ { (w , (hw , hb)) → map♯
        (λ { (x , ((x∈B , x∈w) , (e , (hc , he)))) → (x .fst , x∈B)
           , ( subst (λ s → x .fst ∈ᵗ s)
                 (tmIs-out t δ (w ∷ z ∷ []) zero (suc zero) q hw) x∈w
             , subst ⟨_⟩♯ (ia ((x .fst , x∈B) ∷ δ) e
                 (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ w ∷ z ∷ [])
                   zero (suc zero) (suc (suc (suc zero))) q refl hc)) he ) })
        hb })

    bwd : ⟨ δ ⊨ᴮ (∃̇∈ t a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∃̇∈ t a)) ⟩♯
    bwd h = cond∃∈-in B (mapTm intoL t) (mapFo intoL a) z (map♯
      (λ { (x , (hx , ha)) → intoL T
         , ( tmIs-in t δ (intoL T ∷ z ∷ []) zero (suc zero) q refl
           , ∣ intoL x , ((x .snd , hx) , (envFor (x ∷ δ)
             , ( consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ intoL T ∷ z ∷ [])
                   zero (suc zero) (suc (suc (suc zero))) q refl
                   (envFor-graph (x ∷ δ))
               , subst ⟨_⟩♯ (sym (ia (x ∷ δ) (envFor (x ∷ δ))
                   (envFor-graph (x ∷ δ)))) ha ))) ∣♯ ) })
      h)

  step∀∈ : ∀ {n} (t : Term DB.SM n) (a : Formula DB.SM (suc n))
         → Adequate a → Adequate (∀̇∈ t a)
  step∀∈ t a ia δ z q = Sat-cond (mapFo intoL (∀̇∈ t a)) δ z q ∙ hProp♯≡ fwd bwd
    where
    T = ⟦ t ⟧ᴮ δ

    fwd : ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇∈ t a)) ⟩♯ → ⟨ δ ⊨ᴮ (∀̇∈ t a) ⟩♯
    fwd h x hx = subst ⟨_⟩♯ (ia (x ∷ δ) (envFor (x ∷ δ)) (envFor-graph (x ∷ δ)))
      (cond∀∈-out B (mapTm intoL t) (mapFo intoL a) z h (intoL T)
        (tmIs-in t δ (intoL T ∷ z ∷ []) zero (suc zero) q refl)
        (intoL x) (envFor (x ∷ δ)) (x .snd) hx
        (consAtL-in δ x (envFor (x ∷ δ) ∷ intoL x ∷ intoL T ∷ z ∷ [])
          zero (suc zero) (suc (suc (suc zero))) q refl (envFor-graph (x ∷ δ))))

    bwd : ⟨ δ ⊨ᴮ (∀̇∈ t a) ⟩♯ → ⟨ (z ∷ []) ⊨ cond B (mapFo intoL (∀̇∈ t a)) ⟩♯
    bwd k = cond∀∈-in B (mapTm intoL t) (mapFo intoL a) z
      (λ w hw x e x∈B x∈w hc → subst ⟨_⟩♯
        (sym (ia ((x .fst , x∈B) ∷ δ) e
          (consAtL-out δ (x .fst , x∈B) (e ∷ x ∷ w ∷ z ∷ [])
            zero (suc zero) (suc (suc (suc zero))) q refl hc)))
        (k (x .fst , x∈B) (subst (λ s → x .fst ∈ᵗ s)
          (tmIs-out t δ (w ∷ z ∷ []) zero (suc zero) q hw) x∈w)))

  Sat-spec : ∀ {n} (φ : Formula DB.SM n) → Adequate φ
  Sat-spec (t ∈̇ u)  = step∈ t u
  Sat-spec (t ≐ u)  = step≐ t u
  Sat-spec (a ∧̇ b)  = step∧ a b (Sat-spec a) (Sat-spec b)
  Sat-spec (a ∨̇ b)  = step∨ a b (Sat-spec a) (Sat-spec b)
  Sat-spec (a ⇒̇ b)  = step⇒ a b (Sat-spec a) (Sat-spec b)
  Sat-spec ⊥̇        = step⊥
  Sat-spec (∃̇ a)    = step∃ a (Sat-spec a)
  Sat-spec (∀̇ a)    = step∀ a (Sat-spec a)
  Sat-spec (∀̇∈ t a) = step∀∈ t a (Sat-spec a)
  Sat-spec (∃̇∈ t a) = step∃∈ t a (Sat-spec a)
```

```agda
  private
    inB : (m : ⟪ B .fst ⟫) → ⟪ B .fst ⟫↪ m ∈ᵗ B .fst
    inB m = member (B .fst) m

    tab : ∀ {n} → Ix B n → Vec DB.SM n
    tab {0} g = []
    tab {suc n} g = (⟪ B .fst ⟫↪ (g zero) , inB (g zero)) ∷ tab (λ i → g (suc i))

    tab-values : ∀ {n} (g : Ix B n) → values (tab g) ≡ (λ i → ⟪ B .fst ⟫↪ (g i))
    tab-values {0} g = funExt (λ ())
    tab-values {suc n} g = funExt
      (λ { zero → refl
         ; (suc i) → funExt⁻ (tab-values (λ j → g (suc j))) i })

    tab-graph : ∀ {n} (g : Ix B n) → graph (tab g) ≡ (envS B g) .fst
    tab-graph g = cong env (tab-values g)

  envSet-vectors : ∀ {n} (z : S) → ⟨ z ∈ˢ envSet B n ⟩♯
                 → ∥ Σ[ δ ∶ Vec DB.SM n ] (z .fst ≡ graph δ) ∥♯[ ℓ ]
  envSet-vectors {n} z h = map♯
    (λ { (g , qg) → tab g , qg ∙ sym (tab-graph g) }) (envSet-out B n z h)

  Sat-out : ∀ {n} (φ : Formula DB.SM n) (z : S)
          → ⟨ z ∈ˢ Sat B (mapFo intoL φ) ⟩♯
          → ∥ (Σ[ δ ∶ Vec DB.SM n ] ((z .fst ≡ graph δ) × ⟨ δ ⊨ᴮ φ ⟩♯)) ∥♯[ ℓ ]
  Sat-out {n} φ z h = map♯
    (λ { (g , qg) → tab g , (qg ∙ sym (tab-graph g)
       , subst ⟨_⟩♯ (Sat-spec φ (tab g) z (qg ∙ sym (tab-graph g))) h) })
    (envSet-out B n z (subst ⟨_⟩♯ (Sat-mem B (mapFo intoL φ) z) h .fst))
```

```agda
  private
    mapFo-fuse : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n)
               → mapFo intoL (mapFo DB.ι ψ) ≡ mapFo asConst ψ
    mapFo-fuse = mapFo-comp DB.ι intoL

    graph-single : (m : ⟪ B .fst ⟫)
                 → (envS B (λ _ → m)) .fst ≡ graph (DB.ι m ∷ [])
    graph-single m = cong env (funExt (λ { zero → refl ; (suc ()) }))

  Sat-small-spec : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (δ : Vec DB.SM n) (z : S)
                 → z .fst ≡ graph δ
                 → (z ∈ˢ Sat B (mapFo asConst ψ)) ≡ (δ ⊨ᴮ mapFo DB.ι ψ)
  Sat-small-spec ψ δ z q = cong (λ χ → z ∈ˢ Sat B χ) (sym (mapFo-fuse ψ))
    ∙ Sat-spec (mapFo DB.ι ψ) δ z q

  defSet-Sat : (ψ : Formula ⟪ B .fst ⟫ 1) (m : ⟪ B .fst ⟫)
             → (⟪ B .fst ⟫↪ m ∈ DB.defSet ψ)
             ≡ (envS B (λ _ → m) ∈ˢ Sat B (mapFo asConst ψ))
  defSet-Sat ψ m =
      DB.defSet-mem ψ m
    ∙ sym (⊨-map DB.𝒮M DB.ι id ψ (DB.ι m ∷ []))
    ∙ sym (Sat-spec (mapFo DB.ι ψ) (DB.ι m ∷ []) (envS B (λ _ → m))
             (graph-single m))
    ∙ cong (λ χ → envS B (λ _ → m) ∈ˢ Sat B χ) (mapFo-fuse ψ)
```

</div>
</details>

