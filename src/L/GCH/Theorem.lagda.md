```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe satisfies GCH
<!--zh-->
# 可构造宇宙满足 GCH
<!--ja-->
# 構成可能宇宙は GCH を満たす
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves that the constructible universe satisfies the generalized continuum hypothesis (`L⊨GCH`{.Agda}), the statement `GCHStatement`{.Agda} for the model `L⊨ZF`{.Agda}. It feeds the stage counting (`stage-counted`{.Agda}), the bounded subset theorem (`internal-bounded-subset`{.Agda}) and the injection of successor cardinals into the power set (`succ-into-power`{.Agda}) to the assembly `gch-from-internal-bill`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明可构造宇宙满足广义连续统假设 (`L⊨GCH`{.Agda})，即模型 `L⊨ZF`{.Agda} 上的陈述 `GCHStatement`{.Agda}。证明把[层]{.term-ref #stage}的计数 (`stage-counted`{.Agda})、有界子集定理 (`internal-bounded-subset`{.Agda}) 与后继基数到幂集的单射 (`succ-into-power`{.Agda}) 交给装配引理 `gch-from-internal-bill`{.Agda}。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能宇宙が一般連続体仮説を満たすことを証明する (`L⊨GCH`{.Agda})。これはモデル `L⊨ZF`{.Agda} に対する主張 `GCHStatement`{.Agda} である。段階の計数 (`stage-counted`{.Agda})、有界部分集合定理 (`internal-bounded-subset`{.Agda})、後続基数の冪集合への単射 (`succ-into-power`{.Agda}) を組み立て `gch-from-internal-bill`{.Agda} に渡す。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.Theorem {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import L.Model {ℓ} using ( L⊨ZF )
open import L.GCH {ℓ} Ω♯r using ( GCHStatement )
open import L.GCH.Assembly {ℓ} nr Ω♯r using ( gch-from-internal-bill )
open import L.GCH.StageInjection {ℓ} nr Ω♯r using ( stage-counted )
open import L.GCH.SuccessorIntoPowerSet {ℓ} nr Ω♯r using ( succ-into-power )
open import L.GCH.BoundedSubset {ℓ} nr Ω♯r using ( internal-bounded-subset )
```

```agda
L⊨GCH : GCHStatement (L⊨ZF nr Ω♯r)
L⊨GCH = gch-from-internal-bill (L⊨ZF nr Ω♯r) stage-counted internal-bounded-subset
          (succ-into-power (L⊨ZF nr Ω♯r))
```
