```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Closure of the satisfaction slot
<!--zh-->
# 满足关系槽位的封闭性
<!--ja-->
# 充足関係スロットの閉性
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves that the slot of a formula, the set of keys of the formula and of all its subformulas, satisfies `closedAt`{.Agda}, with one clause for each of the seven constructors that carry subformulas. This is the closure premise needed to define a recursion over those keys. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明一条公式的槽位，即该公式及其所有子公式的键所成之集，满足 `closedAt`{.Agda}；对带有子公式的七种构造子各有一条子句。这是在这些键上定义递归所需的封闭性前提。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、論理式のスロット、すなわちその論理式とそのすべての部分式の鍵からなる集合が `closedAt`{.Agda} を満たすことを証明する。部分式を持つ七つの構成子のそれぞれに一つの節がある。これは、それらの鍵の上で再帰を定義するために必要な閉性の前提である。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SlotClosure {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; _∧̇_; _∨̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Coding.Model {ℓ} Ω♯r using ( module LCode; prʟ; prʟ-fst )
open import L.Coding.Closure {ℓ} Ω♯r
  using ( closedAt; closedAt-in; binSameClosed-in; unSuccClosed-in; binSuccClosed-in; binShapeAt; unShapeAt; bothSameAt; oneSuccAt; succSndAt )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Coding.SatisfactionTable {ℓ} ds Ω♯r
  using ( keyʟ; keyʟ-shape; slot; satTable; slot-inv; module Parts )
```

<!--en-->
## The closure demand on the slot

The slot of a formula `φ`{.Agda} lists the key of `φ`{.Agda} and the keys of all its subformulas. The formula `closedAt`{.Agda} says of a set of keys that it contains, for each key of a compound formula, the keys of the immediate subformulas that the constructor demands. The slot is expected to satisfy it, since it contains the keys of all subformulas. We prove this, so that the slot can serve as the domain of a recursion over keys. The statement `slotClosed`{.Agda} is a satisfaction in the constructible universe, in an environment whose entries are the base set `B`{.Agda}, the table, the slot and an ambient environment `γ`{.Agda}. As in the preceding chapters, `S`{.Agda} is the carrier of that universe, `x ∈ᵗ y`{.Agda} is membership in the hierarchy, and `_⊨̃_`{.Agda} is satisfaction in the constructible universe. The connectives `_∧̃_`{.Agda} on truth values come from `Connectives`{.Agda}.
<!--zh-->
## 槽位上的封闭性要求

公式 `φ`{.Agda} 的槽位列出 `φ`{.Agda} 的键以及它所有子公式的键。公式 `closedAt`{.Agda} 对一个键集断言：对复合公式的每个键，其构造子所要求的直接子公式的键也在其中。槽位应当满足它，因为它含有所有子公式的键。我们证明这一点，使槽位可以充当键上递归的定义域。命题 `slotClosed`{.Agda} 是可构造宇宙中的满足关系，所在环境的各项依次是基集 `B`{.Agda}、表、槽位和一个外围环境 `γ`{.Agda}。与前面各章一样，`S`{.Agda} 是该宇宙的载体，`x ∈ᵗ y`{.Agda} 是累积层级中的成员关系，`_⊨̃_`{.Agda} 是可构造宇宙中的满足关系。真值上的联结词 `_∧̃_`{.Agda} 取自 `Connectives`{.Agda}。
<!--ja-->
## スロットへの閉性の要求

論理式 `φ`{.Agda} のスロットは、`φ`{.Agda} の鍵とそのすべての部分式の鍵を並べる。論理式 `closedAt`{.Agda} は鍵の集合について、複合論理式の各鍵に対し、その構成子が要求する直接の部分式の鍵が含まれることを述べる。スロットはすべての部分式の鍵を含むので、これを満たすはずである。これを証明し、スロットを鍵の上の再帰の定義域として使えるようにする。命題 `slotClosed`{.Agda} は構成可能宇宙での充足であり、環境の項は順に基底集合 `B`{.Agda}、表、スロット、周囲の環境 `γ`{.Agda} である。これまでの章と同様に、`S`{.Agda} はその宇宙の台、`x ∈ᵗ y`{.Agda} は階層での帰属関係、`_⊨̃_`{.Agda} は構成可能宇宙での充足関係である。真理値の上の結合子 `_∧̃_`{.Agda} は `Connectives`{.Agda} による。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
## Rebuilding keys from codes

From here on a base set `B : S`{.Agda} is fixed. The closure demand speaks of keys of the form `pr ar p`{.Agda}, where `p`{.Agda} is a code taken apart from a key, whereas the slot is built from keys `keyʟ χ`{.Agda}. Two small equations connect them. The slot of a formula is abbreviated `Sl`{.Agda}.
<!--zh-->
## 由码重建键

从这里起固定基集 `B : S`{.Agda}。封闭性要求谈论的是形如 `pr ar p`{.Agda} 的键，其中 `p`{.Agda} 是从键中拆出的码；而槽位是由键 `keyʟ χ`{.Agda} 构成的。两条小等式把二者联系起来。公式的槽位简记为 `Sl`{.Agda}。
<!--ja-->
## 符号から鍵を組み直す

ここから基底集合 `B : S`{.Agda} を固定する。閉性の要求は `pr ar p`{.Agda} の形の鍵について語る。ここで `p`{.Agda} は鍵から取り出した符号である。一方、スロットは鍵 `keyʟ χ`{.Agda} から作られる。二つの小さな等式がこれらを結ぶ。論理式のスロットを `Sl`{.Agda} と略記する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Sl`{.Agda}) The slot of a formula over the base `B`{.Agda}, abbreviated for use in the lemmas below. It is private.
<!--zh-->
**定义** (`Sl`{.Agda}) 基 `B`{.Agda} 之上公式的槽位，为下面的引理而简记。它是私有的。
<!--ja-->
**定義** (`Sl`{.Agda}) 基底 `B`{.Agda} の上の論理式のスロットで、以下の補題のために略記する。非公開である。
<!--/-->

```agda
  private
    Sl : ∀ {n} → Formula S n → S
    Sl = slot B
```

<!--en-->
**Lemma** (`key≡`{.Agda}) If the arity `ar`{.Agda} is the numeral of the arity `j`{.Agda} of a formula `χ`{.Agda}, and `p`{.Agda} is the underlying set of the code of `χ`{.Agda}, then the pair `pr ar p`{.Agda} is the underlying set of the key of `χ`{.Agda}.
<!--zh-->
**引理** (`key≡`{.Agda}) 若元数 `ar`{.Agda} 是公式 `χ`{.Agda} 的元数 `j`{.Agda} 的数码，且 `p`{.Agda} 是 `χ`{.Agda} 的码的[底层]{.gloss}集合，则对 `pr ar p`{.Agda} 是 `χ`{.Agda} 的键的[底层]{.gloss}集合。
<!--ja-->
**補題** (`key≡`{.Agda}) 元数 `ar`{.Agda} が論理式 `χ`{.Agda} のアリティ `j`{.Agda} の数項であり、`p`{.Agda} が `χ`{.Agda} の符号の基礎となる集合なら、対 `pr ar p`{.Agda} は `χ`{.Agda} の鍵の基礎となる集合である。
<!--/-->

```agda
  key≡ : ∀ {j} (χ : Formula S j) (ar p : V♯) → # j ≡ ar
       → p ≡ (LCode.⌜ χ ⌝) .fst → pr ar p ≡ (keyʟ χ) .fst
```

<!--en-->
**Proof** The two equations `qa`{.Agda} and `qp`{.Agda} rewrite the pair into the pair of the numeral of `j`{.Agda} and the code of `χ`{.Agda}, by `numeralL-fst`{.Agda}. The equation `prʟ-fst`{.Agda} then identifies it with the underlying set of `keyʟ χ`{.Agda}.
<!--zh-->
**证明** 两条等式 `qa`{.Agda} 与 `qp`{.Agda} 把这个对改写为 `j`{.Agda} 的数码与 `χ`{.Agda} 的码的对，其中用到 `numeralL-fst`{.Agda}。再由 `prʟ-fst`{.Agda} 把它等同于 `keyʟ χ`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
**証明** 二つの等式 `qa`{.Agda} と `qp`{.Agda} が対を、`numeralL-fst`{.Agda} を使って `j`{.Agda} の数項と `χ`{.Agda} の符号の対に書き換える。次に `prʟ-fst`{.Agda} がそれを `keyʟ χ`{.Agda} の基礎となる集合と同一視する。
<!--/-->

```agda
  key≡ {j} χ ar p qa qp =
      cong₂ pr (sym qa) qp
    ∙ cong (λ w → pr w ((LCode.⌜ χ ⌝) .fst)) (sym (numeralL-fst j))
    ∙ sym (prʟ-fst (numeralL j) LCode.⌜ χ ⌝)
```

<!--en-->
**Lemma** (`keyS≡`{.Agda}) The body of a quantifier has arity `suc j`{.Agda} when the quantifier has arity `j`{.Agda}. The same equation therefore holds with the successor numeral: if `ar`{.Agda} is the numeral of `j`{.Agda} and `p`{.Agda} is the underlying set of the code of a formula `χ`{.Agda} of arity `suc j`{.Agda}, then `pr (sucV ar) p`{.Agda} is the underlying set of the key of `χ`{.Agda}.
<!--zh-->
**引理** (`keyS≡`{.Agda}) 量词的元数为 `j`{.Agda} 时，它的主体元数为 `suc j`{.Agda}。因此同一个等式在后继数码下也成立：若 `ar`{.Agda} 是 `j`{.Agda} 的数码，`p`{.Agda} 是元数为 `suc j`{.Agda} 的公式 `χ`{.Agda} 的码的[底层]{.gloss}集合，则 `pr (sucV ar) p`{.Agda} 是 `χ`{.Agda} 的键的[底层]{.gloss}集合。
<!--ja-->
**補題** (`keyS≡`{.Agda}) 量化子のアリティが `j`{.Agda} のとき、その本体のアリティは `suc j`{.Agda} である。したがって同じ等式が後者の数項についても成り立つ。`ar`{.Agda} が `j`{.Agda} の数項で、`p`{.Agda} がアリティ `suc j`{.Agda} の論理式 `χ`{.Agda} の符号の基礎となる集合なら、`pr (sucV ar) p`{.Agda} は `χ`{.Agda} の鍵の基礎となる集合である。
<!--/-->

```agda
  keyS≡ : ∀ {j} (χ : Formula S (suc j)) (ar p : V♯) → # j ≡ ar
        → p ≡ (LCode.⌜ χ ⌝) .fst → pr (sucV ar) p ≡ (keyʟ χ) .fst
```

<!--en-->
**Proof** The argument is the same, with `cong sucV`{.Agda} taking the equation of arities to the successor and `numeralL-fst (suc j)`{.Agda} giving the numeral of the successor arity.
<!--zh-->
**证明** 论证相同，只是用 `cong sucV`{.Agda} 把元数的等式送到后继，用 `numeralL-fst (suc j)`{.Agda} 给出后继元数的数码。
<!--ja-->
**証明** 議論は同じで、`cong sucV`{.Agda} がアリティの等式を後者へ送り、`numeralL-fst (suc j)`{.Agda} が後者のアリティの数項を与える。
<!--/-->

```agda
  keyS≡ {j} χ ar p qa qp =
      cong₂ pr (cong sucV (sym qa)) qp
    ∙ cong (λ w → pr w ((LCode.⌜ χ ⌝) .fst)) (sym (numeralL-fst (suc j)))
    ∙ sym (prʟ-fst (numeralL (suc j)) LCode.⌜ χ ⌝)
```

<!--en-->
## Closure for each shape of constructor

Now fix a formula `φ`{.Agda} and an ambient environment `γ`{.Agda}. The seven constructors with subformulas fall into three shapes, according to the shape of the payload of their codes, and each shape gets one general lemma. The binary connectives carry two subformulas of the same arity. The unbounded quantifiers carry one subformula of the successor arity. The bounded quantifiers carry a term and a subformula of the successor arity, and only the subformula is demanded. Each lemma takes the constructor, the way a formula with its tag is taken apart, the payload equation and the inclusion of the slot of the subformula in the slot of the compound formula. The seven clauses are then instances of these three lemmas.
<!--zh-->
## 各种形状的构造子的封闭性

现在固定一条公式 `φ`{.Agda} 和一个外围环境 `γ`{.Agda}。带有子公式的七个构造子按它们的码的载荷形状分成三类，每一类有一条一般的引理。二元联结词带两个同元数的子公式。无界量词带一个后继元数的子公式。有界量词带一个词项和一个后继元数的子公式，其中只有子公式被要求。每条引理取构造子、带该标签的公式被拆开的方式、载荷等式，以及子公式的槽位包含于复合公式的槽位这一事实。七条子句就是这三条引理的实例。
<!--ja-->
## 構成子の形ごとの閉性

ここで論理式 `φ`{.Agda} と周囲の環境 `γ`{.Agda} を固定する。部分式をもつ七つの構成子は、符号のペイロードの形によって三つの型に分かれ、各型に一般の補題が一つある。二項結合子は同じアリティの二つの部分式をもつ。非有界の量化子は後者のアリティの部分式を一つもつ。有界量化子は項と後者のアリティの部分式をもち、要求されるのは部分式だけである。各補題は、構成子、そのタグをもつ論理式の分解の仕方、ペイロードの等式、部分式のスロットが複合論理式のスロットに含まれることを引数にとる。七つの節はこれら三つの補題の具体例である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (φ : Formula S n) {k : ℕ} (γ : Vec S k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`δ`{.Agda} `Ci`{.Agda})

- `δ`{.Agda} The environment whose first three entries are the base `B`{.Agda}, the table of `φ`{.Agda} and the slot of `φ`{.Agda}, followed by `γ`{.Agda}.
- `Ci`{.Agda} The position of the slot in `δ`{.Agda}, the third entry.

Both are private.
<!--zh-->
**构造** (`δ`{.Agda} `Ci`{.Agda})

- `δ`{.Agda} 环境，其前三项是基 `B`{.Agda}、`φ`{.Agda} 的表和 `φ`{.Agda} 的槽位，其后是 `γ`{.Agda}。
- `Ci`{.Agda} 槽位在 `δ`{.Agda} 中的位置，即第三项。

两者都是私有的。
<!--ja-->
**構成** (`δ`{.Agda} `Ci`{.Agda})

- `δ`{.Agda} 最初の三つの項が基底 `B`{.Agda}、`φ`{.Agda} の表、`φ`{.Agda} のスロットで、その後に `γ`{.Agda} が続く環境。
- `Ci`{.Agda} `δ`{.Agda} の中でのスロットの位置、すなわち三番目の項。

どちらも非公開である。
<!--/-->

```agda
    private
      δ : Vec S (suc (suc (suc k)))
      δ = B ∷ satTable B φ ∷ Sl φ ∷ γ
      Ci : Fin (suc (suc (suc k)))
      Ci = suc (suc zero)
```

<!--en-->
**Lemma** (`binSame`{.Agda}) For a binary connective `op`{.Agda} with tag `k'`{.Agda}, the slot of `φ`{.Agda} satisfies the closure demand of that tag, namely that a key of arity `ar`{.Agda}, tag `k'`{.Agda} and payload `a`{.Agda}, `b`{.Agda} brings with it the keys `pr ar a`{.Agda} and `pr ar b`{.Agda}. The hypotheses are that every formula matching the tag `k'`{.Agda} is `op a' b'`{.Agda}, that the payload of `op a' b'`{.Agda} is the pair of the codes of `a'`{.Agda} and `b'`{.Agda}, and that the slots of `a'`{.Agda} and of `b'`{.Agda} are included in the slot of `op a' b'`{.Agda}.
<!--zh-->
**引理** (`binSame`{.Agda}) 对标签为 `k'`{.Agda} 的二元联结词 `op`{.Agda}，`φ`{.Agda} 的槽位满足该标签的封闭性要求：元数 `ar`{.Agda}、标签 `k'`{.Agda}、载荷 `a`{.Agda}、`b`{.Agda} 的键，带来键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda}。假设是：每个与标签 `k'`{.Agda} 匹配的公式都是 `op a' b'`{.Agda}；`op a' b'`{.Agda} 的载荷是 `a'`{.Agda} 与 `b'`{.Agda} 的码所成的对；`a'`{.Agda} 的槽位与 `b'`{.Agda} 的槽位都包含于 `op a' b'`{.Agda} 的槽位。
<!--ja-->
**補題** (`binSame`{.Agda}) タグ `k'`{.Agda} の二項結合子 `op`{.Agda} に対し、`φ`{.Agda} のスロットはそのタグの閉性の要求を満たす。すなわち、アリティ `ar`{.Agda}、タグ `k'`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵は、鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} を伴う。仮定は、タグ `k'`{.Agda} に適合する論理式はすべて `op a' b'`{.Agda} であること、`op a' b'`{.Agda} のペイロードが `a'`{.Agda} と `b'`{.Agda} の符号の対であること、`a'`{.Agda} のスロットと `b'`{.Agda} のスロットが `op a' b'`{.Agda} のスロットに含まれることである。
<!--/-->

```agda
    binSame : (k' : ℕ) (op : ∀ {m} → Formula S m → Formula S m → Formula S m)
            → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
               → Σ[ a' ∶ Formula S m ] (Σ[ b' ∶ Formula S m ] (ψ ≡ op a' b')))
```

<!--en-->
The second hypothesis connects the coding with the syntax: the payload of `op a' b'`{.Agda} is the constructible pair of the codes of its two immediate subformulas.
<!--zh-->
第二个假设把编码与语法联系起来：`op a' b'`{.Agda} 的载荷是它的两个直接子公式的码所成的可构造有序对。
<!--ja-->
第二の仮定は符号化と構文を結びつける。`op a' b'`{.Agda} のペイロードは、その二つの直接の部分式の符号からなる構成可能な対である。
<!--/-->

```agda
            → (∀ {m} (a' b' : Formula S m)
               → LCode.payOf (op a' b') ≡ prʟ LCode.⌜ a' ⌝ LCode.⌜ b' ⌝)
```

<!--en-->
The last two hypotheses include the slots of the two immediate subformulas in the slot of the compound formula. They are what will move the demanded keys into the slot of `φ`{.Agda}.
<!--zh-->
最后两个假设把两个直接子公式的槽位包含进复合公式的槽位。正是它们将把所要求的键移入 `φ`{.Agda} 的槽位。
<!--ja-->
最後の二つの仮定は、二つの直接の部分式のスロットを複合した論理式のスロットに含める。要求された鍵を `φ`{.Agda} のスロットへ運ぶのは、これらの仮定である。
<!--/-->

```agda
            → (∀ {m} (a' b' : Formula S m) (z : V♯)
               → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op a' b')) .fst)
            → (∀ {m} (a' b' : Formula S m) (z : V♯)
               → z ∈ᵗ (Sl b') .fst → z ∈ᵗ (Sl (op a' b')) .fst)
            → ⟨ δ ⊨̃ binShapeAt Ci k' (bothSameAt Ci) ⟩♯
```

<!--en-->
**Proof** The introduction lemma `binSameClosed-in`{.Agda} reduces the demand to a statement about a key `c`{.Agda} of the slot of `φ`{.Agda} with the given shape `sh`{.Agda}. By `slot-inv`{.Agda}, under a sheaf existential, `c`{.Agda} is the key of a formula `ψ`{.Agda} whose slot is included in that of `φ`{.Agda}. The goal is a conjunction of truth values, so `recΩ`{.Agda} opens the existential.
<!--zh-->
**证明** 引入引理 `binSameClosed-in`{.Agda} 把要求化归为关于槽位中具有给定形状 `sh`{.Agda} 的键 `c`{.Agda} 的命题。由 `slot-inv`{.Agda}，在层化存在量化之下，`c`{.Agda} 是公式 `ψ`{.Agda} 的键，`ψ`{.Agda} 的槽位包含于 `φ`{.Agda} 的槽位。目标是真值的合取，所以 `recΩ`{.Agda} 打开这个存在量化。
<!--ja-->
**証明** 導入の補題 `binSameClosed-in`{.Agda} が要求を、与えられた形 `sh`{.Agda} をもつ `φ`{.Agda} のスロットの鍵 `c`{.Agda} についての主張に帰着させる。`slot-inv`{.Agda} により、層化存在量化の下で、`c`{.Agda} はあるスロットが `φ`{.Agda} のスロットに含まれる論理式 `ψ`{.Agda} の鍵である。目標は真理値の連言なので、`recΩ`{.Agda} が存在量化を開ける。
<!--/-->

```agda
    binSame k' op get payOp inL inR = binSameClosed-in Ci k' δ
      (λ c ar a b c∈ sh → recΩ
        ((pr (ar .fst) (a .fst) ∈ (Sl φ) .fst) ∧̃ (pr (ar .fst) (b .fst) ∈ (Sl φ) .fst))
        (λ { (m , ψ , (q , incl)) →
```

<!--en-->
The reading `keyʟ-shape`{.Agda} shows that `ψ`{.Agda} has the tag `k'`{.Agda} and arity `ar`{.Agda}, so `get`{.Agda} writes it as `op a' b'`{.Agda}, with the equation `eψ`{.Agda}.
<!--zh-->
读取 `keyʟ-shape`{.Agda} 表明 `ψ`{.Agda} 的标签是 `k'`{.Agda}、元数是 `ar`{.Agda}，于是 `get`{.Agda} 把它写成 `op a' b'`{.Agda}，等式为 `eψ`{.Agda}。
<!--ja-->
読み取り `keyʟ-shape`{.Agda} は `ψ`{.Agda} のタグが `k'`{.Agda}、アリティが `ar`{.Agda} であることを示すので、`get`{.Agda} がそれを等式 `eψ`{.Agda} とともに `op a' b'`{.Agda} と書く。
<!--/-->

```agda
          let r  = keyʟ-shape ψ k' (ar .fst) (pr (a .fst) (b .fst)) (sym q ∙ sh)
              g  = get ψ (r .fst)
              a' = g .fst
              b' = g .snd .fst
              eψ = g .snd .snd
```

<!--en-->
The payload equation `pay`{.Agda} is a chain of three steps. The ambient pair of the two codes is the underlying set of their constructible pair, by `prʟ-fst`{.Agda}. That pair is the payload of `op a' b'`{.Agda}, by `payOp`{.Agda}, and along `eψ`{.Agda} this is the payload of `ψ`{.Agda}, which `keyʟ-shape`{.Agda} identified with the pair of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
载荷等式 `pay`{.Agda} 是三步的链。两个码的外围有序对是它们的可构造有序对的[底层]{.gloss}集合，由 `prʟ-fst`{.Agda} 给出。该有序对由 `payOp`{.Agda} 是 `op a' b'`{.Agda} 的载荷，沿 `eψ`{.Agda} 又是 `ψ`{.Agda} 的载荷，而 `keyʟ-shape`{.Agda} 已把后者等同于 `a`{.Agda} 与 `b`{.Agda} 的有序对。
<!--ja-->
ペイロードの等式 `pay`{.Agda} は三段の連鎖である。二つの符号の周囲の対は、`prʟ-fst`{.Agda} により、それらの構成可能な対の基礎集合である。その対は `payOp`{.Agda} により `op a' b'`{.Agda} のペイロードであり、`eψ`{.Agda} に沿って `ψ`{.Agda} のペイロードとなる。`keyʟ-shape`{.Agda} はこれを `a`{.Agda} と `b`{.Agda} の対と同一視していた。
<!--/-->

```agda
              pay = sym (prʟ-fst LCode.⌜ a' ⌝ LCode.⌜ b' ⌝)
                  ∙ cong (λ p → p .fst) (sym (payOp a' b'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
```

<!--en-->
The helper `inψ`{.Agda} moves the key of a formula from the slot of `ψ`{.Agda} to the slot of `φ`{.Agda}, by the inclusion `incl`{.Agda} that came with `ψ`{.Agda}.
<!--zh-->
辅助函数 `inψ`{.Agda} 借助随 `ψ`{.Agda} 一起得到的包含关系 `incl`{.Agda}，把公式的键从 `ψ`{.Agda} 的槽位移到 `φ`{.Agda} 的槽位。
<!--ja-->
補助関数 `inψ`{.Agda} は、`ψ`{.Agda} とともに得た包含 `incl`{.Agda} により、論理式の鍵を `ψ`{.Agda} のスロットから `φ`{.Agda} のスロットへ移す。
<!--/-->

```agda
              inψ : (χ : Formula S m) → (keyʟ χ) .fst ∈ᵗ (Sl ψ) .fst
                  → (keyʟ χ) .fst ∈ᵗ (Sl φ) .fst
              inψ χ h = incl ((keyʟ χ) .fst) h
```

<!--en-->
For the first conjunct, `key≡`{.Agda} identifies `pr ar a`{.Agda} with the key of `a'`{.Agda}, using the first component of `pr-inj pay`{.Agda}. The key of `a'`{.Agda} lies in the slot of `a'`{.Agda} by `Parts.self`{.Agda}, in the slot of `op a' b'`{.Agda} by `inL`{.Agda}, hence along `eψ`{.Agda} in the slot of `ψ`{.Agda}, and finally in the slot of `φ`{.Agda} by `inψ`{.Agda}.
<!--zh-->
对于第一个合取项，`key≡`{.Agda} 利用 `pr-inj pay`{.Agda} 的第一分量，把 `pr ar a`{.Agda} 等同于 `a'`{.Agda} 的键。`a'`{.Agda} 的键由 `Parts.self`{.Agda} 属于 `a'`{.Agda} 的槽位，由 `inL`{.Agda} 属于 `op a' b'`{.Agda} 的槽位，从而沿 `eψ`{.Agda} 属于 `ψ`{.Agda} 的槽位，最后由 `inψ`{.Agda} 属于 `φ`{.Agda} 的槽位。
<!--ja-->
第一の連言肢については、`key≡`{.Agda} が `pr-inj pay`{.Agda} の第一成分を使って、`pr ar a`{.Agda} を `a'`{.Agda} の鍵と同一視する。`a'`{.Agda} の鍵は `Parts.self`{.Agda} により `a'`{.Agda} のスロットに、`inL`{.Agda} により `op a' b'`{.Agda} のスロットに入り、したがって `eψ`{.Agda} に沿って `ψ`{.Agda} のスロットに入り、最後に `inψ`{.Agda} により `φ`{.Agda} のスロットに入る。
<!--/-->

```agda
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (key≡ a' (ar .fst) (a .fst) (r .snd .fst) (sym (pr-inj pay .fst))))
               (inψ a' (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                 (inL a' b' _ (Parts.self B keyʟ a'))))
```

<!--en-->
The second conjunct is symmetric, with `b'`{.Agda}, the second component of `pr-inj pay`{.Agda} and the inclusion `inR`{.Agda}. The existential opened at the start is `slot-inv`{.Agda} applied to the membership of `c`{.Agda}.
<!--zh-->
第二个合取项是对称的，用 `b'`{.Agda}、`pr-inj pay`{.Agda} 的第二分量和包含关系 `inR`{.Agda}。开头打开的存在量化是 `slot-inv`{.Agda} 作用于 `c`{.Agda} 的成员关系所得。
<!--ja-->
第二の連言肢は対称的で、`b'`{.Agda}、`pr-inj pay`{.Agda} の第二成分、包含 `inR`{.Agda} を使う。最初に開いた存在量化は、`c`{.Agda} の帰属に `slot-inv`{.Agda} を適用したものである。
<!--/-->

```agda
           , subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (key≡ b' (ar .fst) (b .fst) (r .snd .fst) (sym (pr-inj pay .snd))))
               (inψ b' (subst (λ w → (keyʟ b') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                 (inR a' b' _ (Parts.self B keyʟ b')))) })
        (slot-inv B φ (c .fst) c∈))
```

<!--en-->
**Construction** (`andC`{.Agda} `orC`{.Agda} `impC`{.Agda})

- `andC`{.Agda} The closure clause for conjunction, with tag 2.
- `orC`{.Agda} The closure clause for disjunction, with tag 3.
- `impC`{.Agda} The closure clause for implication, with tag 4.

Each is `binSame`{.Agda} at the constructor with its tag. The matching data is the identity, since the match of the tag already is the equation `ψ ≡ a' ∧̇ b'`{.Agda}, and the payload equation holds by `refl`{.Agda}. The slot inclusions are `Parts.left`{.Agda} and `Parts.right`{.Agda}.
<!--zh-->
**构造** (`andC`{.Agda} `orC`{.Agda} `impC`{.Agda})

- `andC`{.Agda} 合取的封闭性子句，标签为 2。
- `orC`{.Agda} 析取的封闭性子句，标签为 3。
- `impC`{.Agda} 蕴涵的封闭性子句，标签为 4。

每一个都是在对应构造子及其标签处取 `binSame`{.Agda}。匹配数据取恒等映射，因为标签的匹配本来就是等式 `ψ ≡ a' ∧̇ b'`{.Agda}，载荷等式由 `refl`{.Agda} 成立。槽位的包含关系是 `Parts.left`{.Agda} 与 `Parts.right`{.Agda}。
<!--ja-->
**構成** (`andC`{.Agda} `orC`{.Agda} `impC`{.Agda})

- `andC`{.Agda} 連言についての閉性の節で、タグは 2。
- `orC`{.Agda} 選言についての閉性の節で、タグは 3。
- `impC`{.Agda} 含意についての閉性の節で、タグは 4。

それぞれ、構成子とそのタグでの `binSame`{.Agda} である。タグの適合は初めから等式 `ψ ≡ a' ∧̇ b'`{.Agda} なので、分解のデータは恒等写像であり、ペイロードの等式は `refl`{.Agda} で成り立つ。スロットの包含は `Parts.left`{.Agda} と `Parts.right`{.Agda} である。
<!--/-->

```agda
    andC : ⟨ δ ⊨̃ binShapeAt Ci 2 (bothSameAt Ci) ⟩♯
    andC = binSame 2 _∧̇_ (λ _ m → m) (λ _ _ → refl)
             (λ a' b' → Parts.left B keyʟ (a' ∧̇ b') a' b')
             (λ a' b' → Parts.right B keyʟ (a' ∧̇ b') a' b')
```

<!--en-->
The clause for disjunction is the same instance with the constructor `_∨̇_`{.Agda}.
<!--zh-->
析取的子句是同一个实例，构造子取 `_∨̇_`{.Agda}。
<!--ja-->
選言の節は、構成子を `_∨̇_`{.Agda} とした同じ具体例である。
<!--/-->

```agda
    orC : ⟨ δ ⊨̃ binShapeAt Ci 3 (bothSameAt Ci) ⟩♯
    orC = binSame 3 _∨̇_ (λ _ m → m) (λ _ _ → refl)
            (λ a' b' → Parts.left B keyʟ (a' ∨̇ b') a' b')
            (λ a' b' → Parts.right B keyʟ (a' ∨̇ b') a' b')
```

<!--en-->
The clause for implication uses the constructor `_⇒̇_`{.Agda}.
<!--zh-->
蕴涵的子句使用构造子 `_⇒̇_`{.Agda}。
<!--ja-->
含意の節は構成子 `_⇒̇_`{.Agda} を用いる。
<!--/-->

```agda
    impC : ⟨ δ ⊨̃ binShapeAt Ci 4 (bothSameAt Ci) ⟩♯
    impC = binSame 4 _⇒̇_ (λ _ m → m) (λ _ _ → refl)
             (λ a' b' → Parts.left B keyʟ (a' ⇒̇ b') a' b')
             (λ a' b' → Parts.right B keyʟ (a' ⇒̇ b') a' b')
```

<!--en-->
**Lemma** (`unSucc`{.Agda}) For an unbounded quantifier `op`{.Agda} with tag `k'`{.Agda}, the slot of `φ`{.Agda} satisfies the closure demand of that tag, namely that a key of arity `ar`{.Agda}, tag `k'`{.Agda} and payload `a`{.Agda} brings with it the key `pr (sucV ar) a`{.Agda} of its body. The hypotheses are the same as for `binSame`{.Agda}, adapted to one subformula of the successor arity: every formula matching `k'`{.Agda} is `op a'`{.Agda}, the payload of `op a'`{.Agda} is the code of `a'`{.Agda}, and the slot of `a'`{.Agda} is included in that of `op a'`{.Agda}.
<!--zh-->
**引理** (`unSucc`{.Agda}) 对标签为 `k'`{.Agda} 的无界量词 `op`{.Agda}，`φ`{.Agda} 的槽位满足该标签的封闭性要求：元数 `ar`{.Agda}、标签 `k'`{.Agda}、载荷 `a`{.Agda} 的键，带来其主体的键 `pr (sucV ar) a`{.Agda}。假设与 `binSame`{.Agda} 相同，只是改成一个后继元数的子公式：每个与 `k'`{.Agda} 匹配的公式都是 `op a'`{.Agda}；`op a'`{.Agda} 的载荷是 `a'`{.Agda} 的码；`a'`{.Agda} 的槽位包含于 `op a'`{.Agda} 的槽位。
<!--ja-->
**補題** (`unSucc`{.Agda}) タグ `k'`{.Agda} の非有界量化子 `op`{.Agda} に対し、`φ`{.Agda} のスロットはそのタグの閉性の要求を満たす。すなわち、アリティ `ar`{.Agda}、タグ `k'`{.Agda}、ペイロード `a`{.Agda} の鍵は、その本体の鍵 `pr (sucV ar) a`{.Agda} を伴う。仮定は `binSame`{.Agda} と同様だが、後者のアリティの部分式一つに合わせてある。`k'`{.Agda} に適合する論理式はすべて `op a'`{.Agda} であり、`op a'`{.Agda} のペイロードは `a'`{.Agda} の符号であり、`a'`{.Agda} のスロットは `op a'`{.Agda} のスロットに含まれる。
<!--/-->

```agda
    unSucc : (k' : ℕ) (op : ∀ {m} → Formula S (suc m) → Formula S m)
           → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
              → Σ[ a' ∶ Formula S (suc m) ] (ψ ≡ op a'))
```

<!--en-->
Here the payload is the code of the body itself, not a pair, because the quantifier has a single immediate subformula, one arity higher.
<!--zh-->
这里载荷就是主体本身的码，而不是有序对，因为量词只有一个直接子公式，其元数高一。
<!--ja-->
ここでペイロードは対ではなく本体そのものの符号である。量化子の直接の部分式は一つだけで、そのアリティは一つ高いからである。
<!--/-->

```agda
           → (∀ {m} (a' : Formula S (suc m)) → LCode.payOf (op a') ≡ LCode.⌜ a' ⌝)
           → (∀ {m} (a' : Formula S (suc m)) (z : V♯)
              → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op a')) .fst)
           → ⟨ δ ⊨̃ unShapeAt Ci k' (oneSuccAt Ci) ⟩♯
```

<!--en-->
**Proof** The argument of `binSame`{.Agda} is followed with the introduction lemma `unSuccClosed-in`{.Agda}. The goal is a single membership, a truth value, so `recΩ`{.Agda} again opens the existential.
<!--zh-->
**证明** 论证沿用 `binSame`{.Agda}，使用引入引理 `unSuccClosed-in`{.Agda}。目标是单个成员关系，即真值，所以 `recΩ`{.Agda} 再次打开这个存在量化。
<!--ja-->
**証明** `binSame`{.Agda} の議論を、導入の補題 `unSuccClosed-in`{.Agda} を用いてたどる。目標は単一の帰属、すなわち真理値なので、`recΩ`{.Agda} が再び存在量化を開ける。
<!--/-->

```agda
    unSucc k' op get payOp inA = unSuccClosed-in Ci k' δ
      (λ c ar a c∈ sh → recΩ (pr (sucV (ar .fst)) (a .fst) ∈ (Sl φ) .fst)
        (λ { (m , ψ , (q , incl)) →
```

<!--en-->
The key `c`{.Agda} is the key of some `ψ`{.Agda} by `slot-inv`{.Agda}, and `keyʟ-shape`{.Agda} and `get`{.Agda} write `ψ`{.Agda} as `op a'`{.Agda}.
<!--zh-->
由 `slot-inv`{.Agda}，键 `c`{.Agda} 是某个 `ψ`{.Agda} 的键；`keyʟ-shape`{.Agda} 与 `get`{.Agda} 把 `ψ`{.Agda} 写成 `op a'`{.Agda}。
<!--ja-->
`slot-inv`{.Agda} により鍵 `c`{.Agda} はある `ψ`{.Agda} の鍵であり、`keyʟ-shape`{.Agda} と `get`{.Agda} が `ψ`{.Agda} を `op a'`{.Agda} と書く。
<!--/-->

```agda
          let r  = keyʟ-shape ψ k' (ar .fst) (a .fst) (sym q ∙ sh)
              g  = get ψ (r .fst)
              a' = g .fst
              eψ = g .snd
```

<!--en-->
The payload equation gives that the code of `a'`{.Agda} is `a`{.Agda}. Since the payload is a single code, no pair has to be split.
<!--zh-->
载荷等式给出 `a'`{.Agda} 的码就是 `a`{.Agda}。由于载荷是单个码，不必拆开有序对。
<!--ja-->
ペイロードの等式から `a'`{.Agda} の符号が `a`{.Agda} だと分かる。ペイロードは単一の符号なので、対を分ける必要はない。
<!--/-->

```agda
              pay = cong (λ p → p .fst) (sym (payOp a'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
```

<!--en-->
The body key `pr (sucV ar) a`{.Agda} is the key of `a'`{.Agda} by `keyS≡`{.Agda}.
<!--zh-->
由 `keyS≡`{.Agda}，主体的键 `pr (sucV ar) a`{.Agda} 是 `a'`{.Agda} 的键。
<!--ja-->
本体の鍵 `pr (sucV ar) a`{.Agda} は `keyS≡`{.Agda} により `a'`{.Agda} の鍵である。
<!--/-->

```agda
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (keyS≡ a' (ar .fst) (a .fst) (r .snd .fst) (sym pay)))
```

<!--en-->
That key lies in the slot of `ψ`{.Agda} by `inA`{.Agda} and `Parts.self`{.Agda}, and so in the slot of `φ`{.Agda} by `incl`{.Agda}. The existential is again provided by `slot-inv`{.Agda}.
<!--zh-->
这个键由 `inA`{.Agda} 与 `Parts.self`{.Agda} 属于 `ψ`{.Agda} 的槽位，从而由 `incl`{.Agda} 属于 `φ`{.Agda} 的槽位。存在量化同样由 `slot-inv`{.Agda} 提供。
<!--ja-->
その鍵は `inA`{.Agda} と `Parts.self`{.Agda} によって `ψ`{.Agda} のスロットに入り、したがって `incl`{.Agda} により `φ`{.Agda} のスロットに入る。存在量化はやはり `slot-inv`{.Agda} が与える。
<!--/-->

```agda
               (incl ((keyʟ a') .fst)
                 (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                   (inA a' _ (Parts.self B keyʟ a')))) })
        (slot-inv B φ (c .fst) c∈))
```

<!--en-->
**Lemma** (`binSucc`{.Agda}) For a bounded quantifier `op`{.Agda} with tag `k'`{.Agda}, the slot of `φ`{.Agda} satisfies the closure demand of that tag, namely that a key of arity `ar`{.Agda}, tag `k'`{.Agda} and payload `a`{.Agda}, `b`{.Agda} brings with it the key `pr (sucV ar) b`{.Agda} of its body. Only the second component of the payload is demanded, since the first component is a term and not a subformula. The hypotheses are that every formula matching `k'`{.Agda} is `op t a'`{.Agda}, that the payload of `op t a'`{.Agda} is the pair of the codes of `t`{.Agda} and `a'`{.Agda}, and that the slot of `a'`{.Agda} is included in that of `op t a'`{.Agda}.
<!--zh-->
**引理** (`binSucc`{.Agda}) 对标签为 `k'`{.Agda} 的有界量词 `op`{.Agda}，`φ`{.Agda} 的槽位满足该标签的封闭性要求：元数 `ar`{.Agda}、标签 `k'`{.Agda}、载荷 `a`{.Agda}、`b`{.Agda} 的键，带来其主体的键 `pr (sucV ar) b`{.Agda}。只有载荷的第二分量被要求，因为第一分量是词项而不是子公式。假设是：每个与 `k'`{.Agda} 匹配的公式都是 `op t a'`{.Agda}；`op t a'`{.Agda} 的载荷是 `t`{.Agda} 与 `a'`{.Agda} 的码所成的对；`a'`{.Agda} 的槽位包含于 `op t a'`{.Agda} 的槽位。
<!--ja-->
**補題** (`binSucc`{.Agda}) タグ `k'`{.Agda} の有界量化子 `op`{.Agda} に対し、`φ`{.Agda} のスロットはそのタグの閉性の要求を満たす。すなわち、アリティ `ar`{.Agda}、タグ `k'`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵は、その本体の鍵 `pr (sucV ar) b`{.Agda} を伴う。要求されるのはペイロードの第二成分だけである。第一成分は項であって部分式ではないからである。仮定は、`k'`{.Agda} に適合する論理式はすべて `op t a'`{.Agda} であること、`op t a'`{.Agda} のペイロードが `t`{.Agda} と `a'`{.Agda} の符号の対であること、`a'`{.Agda} のスロットが `op t a'`{.Agda} のスロットに含まれることである。
<!--/-->

```agda
    binSucc : (k' : ℕ)
            → (op : ∀ {m} → Term S m → Formula S (suc m) → Formula S m)
            → (∀ {m} (ψ : Formula S m) → LCode.Match k' ψ
               → Σ[ t ∶ Term S m ] (Σ[ a' ∶ Formula S (suc m) ] (ψ ≡ op t a')))
```

<!--en-->
The payload of `op t a'`{.Agda} pairs the code `LCode.⌜ t ⌝ᵗ`{.Agda} of the bounding term with the code of the body.
<!--zh-->
`op t a'`{.Agda} 的载荷把界定词项的码 `LCode.⌜ t ⌝ᵗ`{.Agda} 与主体的码配成有序对。
<!--ja-->
`op t a'`{.Agda} のペイロードは、限定する項の符号 `LCode.⌜ t ⌝ᵗ`{.Agda} と本体の符号を対にする。
<!--/-->

```agda
            → (∀ {m} (t : Term S m) (a' : Formula S (suc m))
               → LCode.payOf (op t a') ≡ prʟ LCode.⌜ t ⌝ᵗ LCode.⌜ a' ⌝)
```

<!--en-->
Only the slot of the body needs to be included, because the term `t`{.Agda} is not a subformula and has no slot.
<!--zh-->
只需包含主体的槽位，因为词项 `t`{.Agda} 不是子公式，没有槽位。
<!--ja-->
含める必要があるのは本体のスロットだけである。項 `t`{.Agda} は部分式ではなく、スロットをもたないからである。
<!--/-->

```agda
            → (∀ {m} (t : Term S m) (a' : Formula S (suc m)) (z : V♯)
               → z ∈ᵗ (Sl a') .fst → z ∈ᵗ (Sl (op t a')) .fst)
            → ⟨ δ ⊨̃ binShapeAt Ci k' (succSndAt Ci) ⟩♯
```

<!--en-->
**Proof** The argument is that of `unSucc`{.Agda}, with the introduction lemma `binSuccClosed-in`{.Agda} and the pair of payload components.
<!--zh-->
**证明** 论证同 `unSucc`{.Agda}，使用引入引理 `binSuccClosed-in`{.Agda} 和载荷分量之对。
<!--ja-->
**証明** 議論は `unSucc`{.Agda} のものと同じで、導入の補題 `binSuccClosed-in`{.Agda} とペイロード成分の対を用いる。
<!--/-->

```agda
    binSucc k' op get payOp inA = binSuccClosed-in Ci k' δ
      (λ c ar a b c∈ sh → recΩ (pr (sucV (ar .fst)) (b .fst) ∈ (Sl φ) .fst)
        (λ { (m , ψ , (q , incl)) →
```

<!--en-->
The readings `keyʟ-shape`{.Agda} and `get`{.Agda} write `ψ`{.Agda} as `op t a'`{.Agda}. The term `t`{.Agda} plays no role beyond being carried along.
<!--zh-->
读取 `keyʟ-shape`{.Agda} 与 `get`{.Agda} 把 `ψ`{.Agda} 写成 `op t a'`{.Agda}。词项 `t`{.Agda} 除了被带着走，不起任何作用。
<!--ja-->
読み取り `keyʟ-shape`{.Agda} と `get`{.Agda} が `ψ`{.Agda} を `op t a'`{.Agda} と書く。項 `t`{.Agda} は持ち回られるだけで、他の役割はもたない。
<!--/-->

```agda
          let r  = keyʟ-shape ψ k' (ar .fst) (pr (a .fst) (b .fst)) (sym q ∙ sh)
              g  = get ψ (r .fst)
              t  = g .fst
              a' = g .snd .fst
              eψ = g .snd .snd
```

<!--en-->
The payload equation is the chain of `binSame`{.Agda}, now for the pair of the codes of `t`{.Agda} and `a'`{.Agda}.
<!--zh-->
载荷等式就是 `binSame`{.Agda} 中的那条链，只是现在针对 `t`{.Agda} 与 `a'`{.Agda} 的码所成的有序对。
<!--ja-->
ペイロードの等式は `binSame`{.Agda} の連鎖と同じで、今度は `t`{.Agda} と `a'`{.Agda} の符号の対についてのものである。
<!--/-->

```agda
              pay = sym (prʟ-fst LCode.⌜ t ⌝ᵗ LCode.⌜ a' ⌝)
                  ∙ cong (λ p → p .fst) (sym (payOp t a'))
                  ∙ cong (λ w → (LCode.payOf w) .fst) (sym eψ) ∙ r .snd .snd
```

<!--en-->
Split by `pr-inj`{.Agda}, its second component gives that `b`{.Agda} is the code of the body `a'`{.Agda}, and `keyS≡`{.Agda} identifies the key `pr (sucV ar) b`{.Agda} with the key of `a'`{.Agda}.
<!--zh-->
经 `pr-inj`{.Agda} 拆开，它的第二分量给出 `b`{.Agda} 是主体 `a'`{.Agda} 的码，`keyS≡`{.Agda} 再把键 `pr (sucV ar) b`{.Agda} 等同于 `a'`{.Agda} 的键。
<!--ja-->
`pr-inj`{.Agda} で分けると、その第二成分から `b`{.Agda} が本体 `a'`{.Agda} の符号だと分かり、`keyS≡`{.Agda} が鍵 `pr (sucV ar) b`{.Agda} を `a'`{.Agda} の鍵と同一視する。
<!--/-->

```agda
          in subst (λ w → w ∈ᵗ (Sl φ) .fst)
               (sym (keyS≡ a' (ar .fst) (b .fst) (r .snd .fst)
                 (sym (pr-inj pay .snd))))
```

<!--en-->
That key reaches the slot of `φ`{.Agda} through `inA`{.Agda} and `incl`{.Agda}, as in `unSucc`{.Agda}.
<!--zh-->
这个键经 `inA`{.Agda} 与 `incl`{.Agda} 进入 `φ`{.Agda} 的槽位，与 `unSucc`{.Agda} 中相同。
<!--ja-->
その鍵は、`unSucc`{.Agda} と同じく `inA`{.Agda} と `incl`{.Agda} を通って `φ`{.Agda} のスロットに入る。
<!--/-->

```agda
               (incl ((keyʟ a') .fst)
                 (subst (λ w → (keyʟ a') .fst ∈ᵗ (Sl w) .fst) (sym eψ)
                   (inA t a' _ (Parts.self B keyʟ a')))) })
        (slot-inv B φ (c .fst) c∈))
```

<!--en-->
**Construction** (`exC`{.Agda} `allC`{.Agda} `allInC`{.Agda} `exInC`{.Agda})

- `exC`{.Agda} The closure clause for the unbounded existential, with tag 6.
- `allC`{.Agda} The closure clause for the unbounded universal, with tag 7.
- `allInC`{.Agda} The closure clause for the bounded universal, with tag 8.
- `exInC`{.Agda} The closure clause for the bounded existential, with tag 9.

The unbounded quantifiers are instances of `unSucc`{.Agda}, with the slot inclusion `Parts.only`{.Agda}. The bounded quantifiers are instances of `binSucc`{.Agda}, with the same inclusion for the body.
<!--zh-->
**构造** (`exC`{.Agda} `allC`{.Agda} `allInC`{.Agda} `exInC`{.Agda})

- `exC`{.Agda} 无界存在量词的封闭性子句，标签为 6。
- `allC`{.Agda} 无界全称量词的封闭性子句，标签为 7。
- `allInC`{.Agda} 有界全称量词的封闭性子句，标签为 8。
- `exInC`{.Agda} 有界存在量词的封闭性子句，标签为 9。

无界量词是 `unSucc`{.Agda} 的实例，槽位的包含关系是 `Parts.only`{.Agda}。有界量词是 `binSucc`{.Agda} 的实例，对主体用同一个包含关系。
<!--ja-->
**構成** (`exC`{.Agda} `allC`{.Agda} `allInC`{.Agda} `exInC`{.Agda})

- `exC`{.Agda} 非有界存在量化子についての閉性の節で、タグは 6。
- `allC`{.Agda} 非有界全称量化子についての閉性の節で、タグは 7。
- `allInC`{.Agda} 有界全称量化子についての閉性の節で、タグは 8。
- `exInC`{.Agda} 有界存在量化子についての閉性の節で、タグは 9。

非有界の量化子は `unSucc`{.Agda} の具体例で、スロットの包含は `Parts.only`{.Agda} である。有界の量化子は `binSucc`{.Agda} の具体例で、本体について同じ包含を使う。
<!--/-->

```agda
    exC : ⟨ δ ⊨̃ unShapeAt Ci 6 (oneSuccAt Ci) ⟩♯
    exC = unSucc 6 ∃̇_ (λ _ m → m) (λ _ → refl)
            (λ a' → Parts.only B keyʟ (∃̇ a') a')
```

<!--en-->
The universal quantifier is the same instance with the constructor `∀̇_`{.Agda}.
<!--zh-->
全称量词是同一个实例，构造子取 `∀̇_`{.Agda}。
<!--ja-->
全称量化子は、構成子を `∀̇_`{.Agda} とした同じ具体例である。
<!--/-->

```agda
    allC : ⟨ δ ⊨̃ unShapeAt Ci 7 (oneSuccAt Ci) ⟩♯
    allC = unSucc 7 ∀̇_ (λ _ m → m) (λ _ → refl)
             (λ a' → Parts.only B keyʟ (∀̇ a') a')
```

<!--en-->
The bounded universal is an instance of `binSucc`{.Agda} with the constructor `∀̇∈`{.Agda}.
<!--zh-->
有界全称量词是 `binSucc`{.Agda} 在构造子 `∀̇∈`{.Agda} 处的实例。
<!--ja-->
有界全称量化子は、構成子 `∀̇∈`{.Agda} での `binSucc`{.Agda} の具体例である。
<!--/-->

```agda
    allInC : ⟨ δ ⊨̃ binShapeAt Ci 8 (succSndAt Ci) ⟩♯
    allInC = binSucc 8 ∀̇∈ (λ _ m → m) (λ _ _ → refl)
               (λ t a' → Parts.only B keyʟ (∀̇∈ t a') a')
```

<!--en-->
The bounded existential is the instance with the constructor `∃̇∈`{.Agda}.
<!--zh-->
有界存在量词是构造子取 `∃̇∈`{.Agda} 的实例。
<!--ja-->
有界存在量化子は、構成子を `∃̇∈`{.Agda} とした具体例である。
<!--/-->

```agda
    exInC : ⟨ δ ⊨̃ binShapeAt Ci 9 (succSndAt Ci) ⟩♯
    exInC = binSucc 9 ∃̇∈ (λ _ m → m) (λ _ _ → refl)
              (λ t a' → Parts.only B keyʟ (∃̇∈ t a') a')
```

<!--en-->
**Theorem** (`slotClosed`{.Agda}) The slot of `φ`{.Agda} satisfies `closedAt`{.Agda}. The formula `closedAt`{.Agda} is the conjunction of its seven clauses, in the order of the tags, and the conjunction is proved by the seven instances above, which `closedAt-in`{.Agda} turns into a satisfaction of `closedAt`{.Agda}. Satisfying `closedAt`{.Agda} is equivalent to closure of the slot under the keys of immediate subformulas, which is the closure premise that a recursion over these keys needs.
<!--zh-->
**定理** (`slotClosed`{.Agda}) `φ`{.Agda} 的槽位满足 `closedAt`{.Agda}。公式 `closedAt`{.Agda} 是它的七条子句按标签顺序的合取，这个合取由上面的七个实例证明，`closedAt-in`{.Agda} 再把它变成 `closedAt`{.Agda} 的满足。满足 `closedAt`{.Agda} 等价于槽位对直接子公式的键封闭，这正是在这些键上做递归所需的封闭性前提。
<!--ja-->
**定理** (`slotClosed`{.Agda}) `φ`{.Agda} のスロットは `closedAt`{.Agda} を満たす。論理式 `closedAt`{.Agda} は七つの節のタグの順の連言であり、その連言は上の七つの具体例で証明され、`closedAt-in`{.Agda} がそれを `closedAt`{.Agda} の充足に変える。`closedAt`{.Agda} を満たすことは、スロットが直接の部分式の鍵について閉じていることと同値であり、これはこれらの鍵の上の再帰が必要とする閉性の前提である。
<!--/-->

```agda
    slotClosed : ⟨ δ ⊨̃ closedAt Ci ⟩♯
    slotClosed = closedAt-in Ci δ (andC , (orC , (impC
               , (exC , (allC , (allInC , exInC))))))
```

</div>
</details>

</div>
</details>

