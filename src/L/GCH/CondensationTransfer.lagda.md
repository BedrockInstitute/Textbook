```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Transferring structure through condensation
<!--zh-->
# 通过凝聚搬运结构
<!--ja-->
# 凝縮を通して構造を移す
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves condensation (`condenses`{.Agda}): inside a superadequate stage, the Mostowski collapse of an elementary Skolem hull is itself a constructible stage. The proof transfers the bounded description of the stage relation, and the other structure it needs, across the collapse. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明凝聚 (`condenses`{.Agda})：在超充分层内，初等 Skolem 壳的 Mostowski 塌缩本身就是一个可构造[层]{.term-ref #stage}。证明把[层]{.term-ref #stage}关系的有界描述以及所需的其他结构沿塌缩搬运过去。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は凝縮を証明する (`condenses`{.Agda})。強化された十分な段階の内部で、初等的な Skolem 包の Mostowski 崩壊は、それ自身が構成可能段階である。証明では、段階関係の有界な記述と必要な他の構造を崩壊を通して移す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.CondensationTransfer {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; sucV )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using
  ( IsOrd; isL; Lset; Lset-out; Lset-mono; Lset→isL; 𝒟ₒ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; suc-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset-suc; ord∈Lset→∈ )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Lset-suc )
open import L.GCH.SkolemHull {ℓ} Ω♯⁺r using
  ( module HullStage; Δ₀-isOrdAt; module Amb
  ; module Frame; _⊨ₚ_; embed-map; isOrd-at-p )
open import L.GCH.HierarchyDescription {ℓ} Ω♯⁺r using ( stageFo; Δ₀-stageFo; stage-sound; stage-complete )
open import L.GCH.AdequateStages {ℓ} Ω♯⁺r using ( Superadequate; Adequate; Lset∈suc )
```

```agda
open ZFStructure 𝒮ᵥ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
```

```agda
isOrd-at-p-out : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ₚ isOrd-at-p ⟩♯ → IsOrd p
isOrd-at-p-out a p z h =
    ( λ {x₁} {y} y∈x₁ x₁∈p → h .fst x₁ x₁∈p y y∈x₁ )
  , ( λ b b∈p {x₁} {y} y∈x₁ x₁∈b → h .snd b b∈p x₁ x₁∈b y y∈x₁ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Condense (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (pixL : (x : S) → x ∈ᵗ HullStage.C.πX lam ordλ succλ X X⊆L ∅∈λ
        → ⟨ isL x ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  module F = Frame lam ordλ succλ X X⊆L ∅∈λ using (module A; module Carry; module HS)
  module A = F.A using (SM; module SemM; inL)
  module Mse = A.SemM.At A.SM id using (_⊨_)
  module HS = F.HS using (module ASt; module C; module Condense; module H; M)
  module Cy = F.Carry elem using (atL; atM; member-push; push; pull)
```

```agda
  open HS.H using ( Hull⊆L )
```

```agda
  M : S
  M = HS.M
```

```agda
  π : S → S
  π = HS.C.π
```

```agda
  isLλ : (x : S) → x ∈ᵗ Lset lam → ⟨ isL x ⟩
  isLλ = Lset→isL lam ordλ
```

```agda
  Lset∈Lλ : (d : S) → d ∈ᵗ lam → Lset d ∈ᵗ Lset lam
  Lset∈Lλ d d∈λ = Lset-mono {α = lam} {β = sucV d} (succλ d d∈λ) (Lset∈suc d)
```

```agda
  ord∈Lλ : (d : S) → IsOrd d → d ∈ᵗ lam → d ∈ᵗ Lset lam
  ord∈Lλ d od d∈λ =
    Lset-mono {α = lam} {β = sucV d} (succλ d d∈λ) (ord∈Lset-suc d od)
```

```agda
  ord-push : (d : S) (d∈M : d ∈ᵗ M) → IsOrd d → IsOrd (π d)
  ord-push d d∈M od =
    Amb.isOrdAt-out (π d)
      (Cy.push Δ₀-isOrdAt ((d , d∈M) ∷ []) (Amb.isOrdAt-in d od))
```

```agda
  ord-pull : (d : S) (d∈M : d ∈ᵗ M) → IsOrd (π d) → IsOrd d
  ord-pull d d∈M oπd =
    Amb.isOrdAt-out d
      (Cy.pull Δ₀-isOrdAt ((d , d∈M) ∷ []) (Amb.isOrdAt-in (π d) oπd))
```

```agda
  findA : A.SM → Formula A.SM 0
  findA dM = ∃̇ (∃̇ (∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM))))
```

```agda
  stageA : (d γ : S) (od : IsOrd d) (adγ : Adequate γ) (d∈γ : d ∈ᵗ γ)
         → (dM : A.SM) → dM .fst ≡ d
         → d ∈ᵗ Lset lam → Lset d ∈ᵗ Lset lam → Lset γ ∈ᵗ Lset lam
         → ⟨ [] HS.ASt.AbsL.⊨ᵐ mapFo A.inL (findA dM) ⟩♯
  stageA d γ od adγ d∈γ dM ed d∈ Ld∈ Lγ∈ =
```

```agda
    ∣ (Lset γ , Lγ∈) , ∣ (d , d∈) , ∣ (Lset d , Ld∈) , (sat , sym ed) ∣♯ ∣♯ ∣♯
    where
    δ : Vec HS.ASt.SL 3
    δ = (Lset d , Ld∈) ∷ (d , d∈) ∷ (Lset γ , Lγ∈) ∷ []
```

```agda
    amb : ⟨ (Lset d ∷ d ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
    amb = stage-complete γ adγ d od d∈γ
```

```agda
    sat : ⟨ δ HS.ASt.AbsL.⊨ᵐ mapFo A.inL (embed stageFo) ⟩♯
    sat = subst (λ ψ → ⟨ δ HS.ASt.AbsL.⊨ᵐ ψ ⟩♯) (sym (embed-map A.inL stageFo))
            (subst ⟨_⟩♯ (sym (Cy.atL Δ₀-stageFo δ)) amb)
```

```agda
  findP : A.SM → Formula A.SM 0
  findP yM = ∃̇ (∃̇ (∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero))))
```

```agda
  stageP : (y p γ : S) (op : IsOrd p) (adγ : Adequate γ) (p∈γ : p ∈ᵗ γ)
         → (yM : A.SM) → yM .fst ≡ y → y ∈ᵗ Lset p
         → p ∈ᵗ Lset lam → Lset p ∈ᵗ Lset lam → Lset γ ∈ᵗ Lset lam
         → ⟨ [] HS.ASt.AbsL.⊨ᵐ mapFo A.inL (findP yM) ⟩♯
  stageP y p γ op adγ p∈γ yM ey y∈Lp p∈ Lp∈ Lγ∈ =
```

```agda
    ∣ (Lset γ , Lγ∈) , ∣ (p , p∈) , ∣ (Lset p , Lp∈) , (sat , mem) ∣♯ ∣♯ ∣♯
    where
    δ : Vec HS.ASt.SL 3
    δ = (Lset p , Lp∈) ∷ (p , p∈) ∷ (Lset γ , Lγ∈) ∷ []
```

```agda
    amb : ⟨ (Lset p ∷ p ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
    amb = stage-complete γ adγ p op p∈γ
```

```agda
    sat : ⟨ δ HS.ASt.AbsL.⊨ᵐ mapFo A.inL (embed stageFo) ⟩♯
    sat = subst (λ ψ → ⟨ δ HS.ASt.AbsL.⊨ᵐ ψ ⟩♯) (sym (embed-map A.inL stageFo))
            (subst ⟨_⟩♯ (sym (Cy.atL Δ₀-stageFo δ)) amb)
```

```agda
    mem : (A.inL yM) .fst ∈ᵗ Lset p
    mem = subst (λ w → w ∈ᵗ Lset p) (sym ey) y∈Lp
```

```agda
  Witness : S → Type (ℓ-suc ℓ)
  Witness d = ∥ Σ[ z ∶ S ] ( z ∈ᵗ M × Lset d ∈ᵗ M
                           × ⟨ (Lset d ∷ d ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ ) ∥♯[ ℓ ]
```

```agda
  witness : (d : S) → IsOrd d → d ∈ᵗ M → Witness d
  witness d od d∈M = bind♯ (sup d d∈λ) step1
    where
    d∈Lλ : d ∈ᵗ Lset lam
    d∈Lλ = Hull⊆L d d∈M
```

```agda
    d∈λ : d ∈ᵗ lam
    d∈λ = ord∈Lset→∈ lam ordλ d od d∈Lλ
```

```agda
    Ld∈Lλ : Lset d ∈ᵗ Lset lam
    Ld∈Lλ = Lset∈Lλ d d∈λ
```

```agda
    step1 : Σ[ γ ∶ S ] (γ ∈ᵗ lam × d ∈ᵗ γ × Adequate γ) → Witness d
    step1 (γ , γ∈λ , d∈γ , adγ) =
      bind♯ hullSat takeZ
      where
      Lγ∈Lλ : Lset γ ∈ᵗ Lset lam
```

```agda
      Lγ∈Lλ = Lset∈Lλ γ γ∈λ
```

```agda
      dM : A.SM
      dM = d , d∈M
```

```agda
      hullSat : ⟨ [] Mse.⊨ findA dM ⟩♯
      hullSat = subst ⟨_⟩♯ (sym (elem 0 (findA dM) []))
        (stageA d γ od adγ d∈γ dM refl d∈Lλ Ld∈Lλ Lγ∈Lλ)
```

```agda
      finishA : (z d' : A.SM)
              → Σ[ a ∶ A.SM ]
                  ( ⟨ (a ∷ d' ∷ z ∷ []) Mse.⊨ embed stageFo ⟩♯
                  × (d' .fst ≡ d) )
              → Σ[ w ∶ S ] ( w ∈ᵗ M × Lset d ∈ᵗ M
```

```agda
                           × ⟨ (Lset d ∷ d ∷ w ∷ []) ⊨ₚ stageFo ⟩♯ )
      finishA z d' (a , sat , ed) = z .fst , z .snd , Ld∈M , amb'
        where
        amb : ⟨ (a .fst ∷ d' .fst ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
        amb = subst ⟨_⟩♯ (Cy.atM Δ₀-stageFo (a ∷ d' ∷ z ∷ [])) sat
```

```agda
        ea : a .fst ≡ Lset d
        ea = stage-sound (a .fst) (d' .fst) (z .fst)
               (isLλ (a .fst) (Hull⊆L (a .fst) (a .snd)))
               (isLλ (d' .fst) (Hull⊆L (d' .fst) (d' .snd)))
               (isLλ (z .fst) (Hull⊆L (z .fst) (z .snd))) amb
```

```agda
             ∙ cong Lset ed
```

```agda
        Ld∈M : Lset d ∈ᵗ M
        Ld∈M = subst (λ w → w ∈ᵗ M) ea (a .snd)
```

```agda
        amb' : ⟨ (Lset d ∷ d ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
        amb' = subst (λ v → ⟨ (v ∷ d ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯) ea
          (subst (λ p → ⟨ (a .fst ∷ p ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯) ed amb)
```

```agda
      takeD : (z : A.SM)
            → Σ[ d' ∶ A.SM ]
                ⟨ (d' ∷ z ∷ []) Mse.⊨ ∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM)) ⟩♯
            → Witness d
      takeD z (d' , hd) = map♯ (finishA z d') hd
```

```agda
      takeZ : Σ[ z ∶ A.SM ]
                ⟨ (z ∷ []) Mse.⊨ ∃̇ (∃̇ (embed stageFo ∧̇ (var (suc zero) ≐ con dM))) ⟩♯
            → Witness d
      takeZ (z , hz) = bind♯ hz (takeD z)
```

```agda
  commute : (d : S) → IsOrd d → (d∈M : d ∈ᵗ M)
          → Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
  commute d od d∈M =
    rec♯ (((Lset d ∈ M) ∧̃ (Path♯ (π (Lset d)) (Lset (π d)) , nullPath (π (Lset d)) (Lset (π d)))) .fst)
         (((Lset d ∈ M) ∧̃ (Path♯ (π (Lset d)) (Lset (π d)) , nullPath (π (Lset d)) (Lset (π d)))) .snd)
           go (witness d od d∈M)
```

```agda
    where
    go : Σ[ z ∶ S ] ( z ∈ᵗ M × Lset d ∈ᵗ M
                    × ⟨ (Lset d ∷ d ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ )
       → Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
    go (z , z∈M , Ld∈M , amb) = Ld∈M , eq
```

```agda
      where
      pushed : ⟨ (π (Lset d) ∷ π d ∷ π z ∷ []) ⊨ₚ stageFo ⟩♯
      pushed = Cy.push Δ₀-stageFo ((Lset d , Ld∈M) ∷ (d , d∈M) ∷ (z , z∈M) ∷ []) amb
```

```agda
      eq : π (Lset d) ≡ Lset (π d)
      eq = stage-sound (π (Lset d)) (π d) (π z)
             (pixL (π (Lset d)) (HS.C.πX-intro (Lset d) Ld∈M))
             (pixL (π d) (HS.C.πX-intro d d∈M))
             (pixL (π z) (HS.C.πX-intro z z∈M))
```

```agda
             pushed
```

```agda
  stageIn : (δ : S) → IsOrd δ → δ ∈ᵗ HS.C.πX → Lset δ ∈ᵗ HS.C.πX
  stageIn δ oδ δ∈πX =
    recΩ (Lset δ ∈ HS.C.πX) go (HS.C.πX-member δ δ∈πX)
    where
    go : Σ[ d ∶ S ] (d ∈ᵗ M × (π d ≡ δ)) → Lset δ ∈ᵗ HS.C.πX
```

```agda
    go (d , d∈M , e) =
      subst (λ w → w ∈ᵗ HS.C.πX) (cm .snd ∙ cong Lset e)
            (HS.C.πX-intro (Lset d) (cm .fst))
      where
      od : IsOrd d
```

```agda
      od = ord-pull d d∈M (subst IsOrd (sym e) oδ)
```

```agda
      cm : Lset d ∈ᵗ M × (π (Lset d) ≡ Lset (π d))
      cm = commute d od d∈M
```

```agda
  cover : (y : S) → y ∈ᵗ M
        → ∥ Σ[ γ ∶ S ] (IsOrd γ × γ ∈ᵗ HS.C.πX × π y ∈ᵗ Lset γ) ∥♯[ ℓ ]
  cover y y∈M = bind♯ (Lset-out lam y (Hull⊆L y y∈M)) go
    where
    Goal : Type (ℓ-suc ℓ)
```

```agda
    Goal = ∥ Σ[ γ ∶ S ] (IsOrd γ × γ ∈ᵗ HS.C.πX × π y ∈ᵗ Lset γ) ∥♯[ ℓ ]
```

```agda
    go : Σ[ c ∶ S ] (c ∈ᵗ lam × y ∈ᵗ 𝒟ₒ (Lset c)) → Goal
    go (c , c∈λ , y∈D) = bind♯ (sup p p∈λ) go₂
      where
      p : S
      p = sucV c
```

```agda
      p∈λ : p ∈ᵗ lam
      p∈λ = succλ c c∈λ
```

```agda
      op : IsOrd p
      op = suc-ord (mem-ord {A = lam} ordλ c c∈λ)
```

```agda
      y∈Lp : y ∈ᵗ Lset p
      y∈Lp = subst (λ w → y ∈ᵗ w) (sym (Lset-suc c)) y∈D
```

```agda
      go₂ : Σ[ γ ∶ S ] (γ ∈ᵗ lam × p ∈ᵗ γ × Adequate γ) → Goal
      go₂ (γ , γ∈λ , p∈γ , adγ) = bind♯ hullSat takeZ
        where
        yM : A.SM
        yM = y , y∈M
```

```agda
        hullSat : ⟨ [] Mse.⊨ findP yM ⟩♯
        hullSat = subst ⟨_⟩♯ (sym (elem 0 (findP yM) []))
          (stageP y p γ op adγ p∈γ yM refl y∈Lp
            (ord∈Lλ p op p∈λ) (Lset∈Lλ p p∈λ) (Lset∈Lλ γ γ∈λ))
```

```agda
        finishP : (z a : A.SM)
                → Σ[ u ∶ A.SM ]
                    ( ⟨ (u ∷ a ∷ z ∷ []) Mse.⊨ embed stageFo ⟩♯
                    × y ∈ᵗ u .fst )
                → Σ[ β ∶ S ] (IsOrd β × β ∈ᵗ HS.C.πX
```

```agda
                              × π y ∈ᵗ Lset β)
        finishP z a (u , sat , y∈u) =
          π p′ , ord-push p′ (a .snd) op′ , HS.C.πX-intro p′ (a .snd) , πy∈
          where
          amb : ⟨ (u .fst ∷ a .fst ∷ z .fst ∷ []) ⊨ₚ stageFo ⟩♯
```

```agda
          amb = subst ⟨_⟩♯ (Cy.atM Δ₀-stageFo (u ∷ a ∷ z ∷ [])) sat
```

```agda
          p′ : S
          p′ = a .fst
```

```agda
          op′ : IsOrd p′
          op′ = isOrd-at-p-out (u .fst) p′ (z .fst) (amb .fst)
```

```agda
          u≡ : u .fst ≡ Lset p′
          u≡ = stage-sound (u .fst) p′ (z .fst)
                 (isLλ (u .fst) (Hull⊆L (u .fst) (u .snd)))
                 (isLλ p′ (Hull⊆L p′ (a .snd)))
                 (isLλ (z .fst) (Hull⊆L (z .fst) (z .snd))) amb
```

```agda
          y∈Lp′ : y ∈ᵗ Lset p′
          y∈Lp′ = subst (λ v → y ∈ᵗ v) u≡ y∈u
```

```agda
          cm : Lset p′ ∈ᵗ M × (π (Lset p′) ≡ Lset (π p′))
          cm = commute p′ op′ (a .snd)
```

```agda
          πy∈ : π y ∈ᵗ Lset (π p′)
          πy∈ = subst (λ w → π y ∈ᵗ w) (cm .snd)
                  (Cy.member-push (Lset p′) y (cm .fst) y∈M y∈Lp′)
```

```agda
        takeA : (z : A.SM)
              → Σ[ a ∶ A.SM ]
                  ⟨ (a ∷ z ∷ []) Mse.⊨ ∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero)) ⟩♯
              → Goal
        takeA z (a , ha) = map♯ (finishP z a) ha
```

```agda
        takeZ : Σ[ z ∶ A.SM ]
                  ⟨ (z ∷ []) Mse.⊨ ∃̇ (∃̇ (embed stageFo ∧̇ (con yM ∈̇ var zero))) ⟩♯
              → Goal
        takeZ (z , hz) = bind♯ hz (takeA z)
```

```agda
  module Cn = HS.Condense stageIn cover using (condenses)
```

```agda
  condenses : Σ[ β ∶ S ] (IsOrd β × (HS.C.πX ≡ Lset β))
  condenses = Cn.condenses
```

</div>
</details>

