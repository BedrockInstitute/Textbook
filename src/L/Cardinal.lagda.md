```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cardinals and coded injections inside L
<!--zh-->
# L 内部的基数与编码单射
<!--ja-->
# L の内部における基数と符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter defines cardinals inside the constructible universe through injections. An internal injection `InjL`{.Agda} is witnessed by a constructible graph (`InjCode`{.Agda}); a set is a cardinal, `IsCardinalL`{.Agda}, when it injects into none of its own members, and `SuccCardL`{.Agda} relates a cardinal to the least cardinal above it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, null resizing, is not needed here.
<!--zh-->
本章借助单射在可构造宇宙内部定义基数。内部单射 `InjL`{.Agda} 由一个可构造的图作见证 (`InjCode`{.Agda})；一个集合是基数 `IsCardinalL`{.Agda}，当且仅当它不单射到自己的任何成员中；`SuccCardL`{.Agda} 把一个基数与其上方最小的基数联系起来。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条零化命题降级在这里用不到。
<!--ja-->
本章は単射を通じて構成可能宇宙の内部で基数を定義する。内部の単射 `InjL`{.Agda} は構成可能なグラフを証拠とし (`InjCode`{.Agda})、集合が基数 `IsCardinalL`{.Agda} であるとは、自分自身のどの成員への単射ももたないことである。`SuccCardL`{.Agda} は基数と、その上にある最小の基数を結びつける。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの零化命題リサイズはここでは必要ない。
<!--/-->

```agda
module L.Cardinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( sucV; self∈sucV )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset→isL )
open import L.Ordinal {ℓ} Ω♯r using ( suc-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Ordinal.SquareLaw {ℓ} Ω♯r using ( ordSWO )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
open import L.Coding.Model {ℓ} Ω♯r using ( svAt; domAt )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( _⊆ˢ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
_↪_ : Type ℓ → Type ℓ → Type ℓ
X ↪ Y = Σ[ f ∶ (X → Y) ] ((x y : X) → f x ≡ f y → x ≡ y)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastCardInjL (α : S) (oα : IsOrd (α .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  hSucα : ⟨ isL (sucV (α .fst)) ⟩
  hSucα = Lset→isL (sucV (sucV (α .fst))) (suc-ord (suc-ord oα)) (sucV (α .fst))
            (ord∈Lset-suc (sucV (α .fst)) (suc-ord oα))

  up : ⟪ sucV (α .fst) ⟫ → S
  up m = ⟪ sucV (α .fst) ⟫↪ m , isL-trans (member (sucV (α .fst)) m) hSucα

  opaque
    w : SWO♯ (⟪ sucV (α .fst) ⟫)
    w = ordSWO (sucV (α .fst)) (suc-ord oα)

  opaque
    unfolding w
    w-lt : (m n : ⟪ sucV (α .fst) ⟫)
         → let module W = SWO♯ w in (m W.<∙ n) ≡ (⟪ sucV (α .fst) ⟫↪ m ∈ᵗ ⟪ sucV (α .fst) ⟫↪ n)
    w-lt m n = refl

  self : ⟪ sucV (α .fst) ⟫
  self = ∈-asFiber (self∈sucV (α .fst)) .fst

  self-eq : ⟪ sucV (α .fst) ⟫↪ self ≡ α .fst
  self-eq = ∈-asFiber (self∈sucV (α .fst)) .snd
```

</div>
</details>

```agda
InjCode : S → S → S → Type (ℓ-suc ℓ)
InjCode F a b =
    ⟨ (F ∷ a ∷ []) ⊨ svAt zero ⟩♯
  × ⟨ (F ∷ a ∷ []) ⊨ domAt zero (suc zero) ⟩♯
  × ⟨ (F ∷ a ∷ []) ⊨ injAt zero ⟩♯
  × ((x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ b .fst)

InjL : S → S → Type (ℓ-suc ℓ)
InjL a b = ∥ Σ[ F ∶ S ] InjCode F a b ∥♯[ ℓ ]

IsCardinalL : S → Type (ℓ-suc ℓ)
IsCardinalL κ = (δ : S) → δ .fst ∈ᵗ κ .fst → (InjL κ δ → ⊥₀)

SuccCardL : S → S → Type (ℓ-suc ℓ)
SuccCardL δ κ =
    IsOrd (δ .fst)
  × IsCardinalL δ
  × (κ .fst ∈ᵗ δ .fst)
  × ((c : S) → IsOrd (c .fst) → IsCardinalL c → κ .fst ∈ᵗ c .fst → ⟨ δ ⊆ˢ c ⟩♯)
```
