```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Satisfaction tables over subformulas
<!--zh-->
# 子公式上的满足关系表
<!--ja-->
# 部分式上の充足関係表
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter builds, for each formula, the table `satTable`{.Agda} whose entries pair the key of each subformula with its set `Sat`{.Agda}, together with the slot `slot`{.Agda} of keys that indexes it. It proves that a key determines the value recorded beside it and computes which subkeys each constructor tag determines. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章对每条公式构造表 `satTable`{.Agda}，其条目把各子公式的键与它的集合 `Sat`{.Agda} 配成对，并构造给它编号的键槽位 `slot`{.Agda}。本章证明一个键决定记在它旁边的取值，并算出每个构造子标签所决定的子键。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は各論理式に対して表 `satTable`{.Agda} を構成する。その項目は、各部分式の鍵とその集合 `Sat`{.Agda} の対であり、これに添字を与える鍵のスロット `slot`{.Agda} も構成する。ひとつの鍵がその横に記録された値を決定することを証明し、各構成子のタグが定める部分鍵を求める。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SatisfactionTable {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; PathΩ )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ω♯r using ( module LCode; prʟ; prʟ-fst )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r
  using ( tree; Of; tree-inv )
  renaming ( module Parts to TreeParts )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r using ( Sat )
```

<!--en-->
## Keys of formulas

A satisfaction table records, for each subformula, the set of environments that satisfy it, and it must say which subformula an entry belongs to. An entry is identified by the key of its formula: the numeral of its arity paired with its code. The arity is part of the key because the code alone does not determine it, since the code of falsity, for one, does not mention the arity. We work in the constructible universe, where `S`{.Agda} is the carrier and `x ∈ᵗ y`{.Agda} is membership in the hierarchy. The path induction `J`{.Agda} is used once below, to transport along an equality of arities.
<!--zh-->
## 公式的键

满足关系表为每个子公式记录满足它的环境之集，并且必须说明一个条目属于哪个子公式。条目由其公式的键来识别：键是其元数的数码与其码配成的对。元数是键的一部分，因为仅凭码并不能确定元数，例如假的码就不提及元数。我们在可构造宇宙中工作，`S`{.Agda} 是它的载体，`x ∈ᵗ y`{.Agda} 是累积层级中的成员关系。路径归纳 `J`{.Agda} 在下文只用一次，用来沿元数之间的等式传输。
<!--ja-->
## 論理式の鍵

充足関係表は各部分式について、それを充足する環境の集合を記録し、項目がどの部分式に属するかを示さなければならない。項目はその論理式の鍵で識別される。鍵とは、そのアリティの数項と符号の対である。符号だけではアリティが定まらない。たとえば偽の符号はアリティに言及しない。このためアリティを鍵に含める。構成可能宇宙で議論し、`S`{.Agda} はその台、`x ∈ᵗ y`{.Agda} は階層での帰属関係である。経路帰納法 `J`{.Agda} は以下で一度だけ、アリティの間の等式に沿った輸送に使う。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( J )
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Definition** (`keyʟ`{.Agda}) The key of a formula `φ`{.Agda} of arity `n`{.Agda} is the pair of the numeral `numeralL n`{.Agda} with the code `LCode.⌜ φ ⌝`{.Agda}, formed by the pairing `prʟ`{.Agda} of the constructible universe. Pairing is injective, so the key determines both the arity and the code.
<!--zh-->
**定义** (`keyʟ`{.Agda}) 元数为 `n`{.Agda} 的公式 `φ`{.Agda} 的键，是数码 `numeralL n`{.Agda} 与码 `LCode.⌜ φ ⌝`{.Agda} 经可构造宇宙的配对 `prʟ`{.Agda} 所成的对。配对是单射，所以键同时确定元数与码。
<!--ja-->
**定義** (`keyʟ`{.Agda}) アリティ `n`{.Agda} の論理式 `φ`{.Agda} の鍵は、数項 `numeralL n`{.Agda} と符号 `LCode.⌜ φ ⌝`{.Agda} を、構成可能宇宙の対 `prʟ`{.Agda} で組にしたものである。対は単射なので、鍵はアリティと符号の両方を定める。
<!--/-->

```agda
keyʟ : ∀ {n} → Formula S n → S
keyʟ {n} φ = prʟ (numeralL n) LCode.⌜ φ ⌝
```

<!--en-->
## The table and its slot

From here on a base set `B : S`{.Agda} is fixed. The table of a formula `φ`{.Agda} gathers one entry for each subformula `χ`{.Agda} of `φ`{.Agda}, the entry pairing the key of `χ`{.Agda} with the set `Sat B χ`{.Agda} of environments that satisfy `χ`{.Agda}. The slot gathers the keys alone. The slot is the domain on which the table is a function from keys to sets, and the rest of the chapter shows exactly that.
<!--zh-->
## 表及其键槽位

从这里起固定基集 `B : S`{.Agda}。公式 `φ`{.Agda} 的表为 `φ`{.Agda} 的每个子公式 `χ`{.Agda} 收集一个条目，条目把 `χ`{.Agda} 的键与满足 `χ`{.Agda} 的环境之集 `Sat B χ`{.Agda} 配成对。槽位则只收集键。槽位是表作为从键到集合的函数时的定义域，本章其余部分证明的正是这一点。
<!--ja-->
## 表とそのスロット

ここから基底集合 `B : S`{.Agda} を固定する。論理式 `φ`{.Agda} の表は `φ`{.Agda} の各部分式 `χ`{.Agda} につき一つの項目を集める。項目は `χ`{.Agda} の鍵と、`χ`{.Agda} を充足する環境の集合 `Sat B χ`{.Agda} の対である。スロットは鍵だけを集める。スロットは表が鍵から集合への関数になるときの定義域であり、章の残りはまさにこのことを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`ent`{.Agda}) The entry of a formula `φ`{.Agda} pairs its key with its satisfaction set `Sat B φ`{.Agda}.
<!--zh-->
**定义** (`ent`{.Agda}) 公式 `φ`{.Agda} 的条目把它的键与它的满足集 `Sat B φ`{.Agda} 配成对。
<!--ja-->
**定義** (`ent`{.Agda}) 論理式 `φ`{.Agda} の項目は、その鍵と充足集合 `Sat B φ`{.Agda} の対である。
<!--/-->

```agda
  ent : ∀ {n} → Formula S n → S
  ent φ = prʟ (keyʟ φ) (Sat B φ)
```

<!--en-->
**Definition** (`satTable`{.Agda}) The table of a formula is the tree of entries over its subformulas. The construction `tree`{.Agda} takes a function of formulas and collects its values at a formula and at all of its subformulas into one constructible set.
<!--zh-->
**定义** (`satTable`{.Agda}) 公式的表是其子公式上的条目之树。构造 `tree`{.Agda} 取一个以公式为变元的函数，把它在该公式及其所有子公式处的值汇集成一个可构造集合。
<!--ja-->
**定義** (`satTable`{.Agda}) 論理式の表は、その部分式の上の項目の木である。構成 `tree`{.Agda} は論理式の関数を取り、その論理式とすべての部分式での値を一つの構成可能集合に集める。
<!--/-->

```agda
  satTable : ∀ {n} → Formula S n → S
  satTable = tree ent
```

<!--en-->
**Definition** (`slot`{.Agda}) The slot of a formula is the tree of keys, built the same way from `keyʟ`{.Agda}. It lists the keys at which the table has entries.
<!--zh-->
**定义** (`slot`{.Agda}) 公式的槽位是键之树，由 `keyʟ`{.Agda} 以同样方式构造。它列出表中有条目的那些键。
<!--ja-->
**定義** (`slot`{.Agda}) 論理式のスロットは鍵の木であり、`keyʟ`{.Agda} から同じ方法で作る。表が項目をもつ鍵を並べたものである。
<!--/-->

```agda
  slot : ∀ {n} → Formula S n → S
  slot = tree keyʟ
```

<!--en-->
The facts about trees are proved for an arbitrary function `f`{.Agda} of formulas. The submodule `Parts`{.Agda} re-exports them for a chosen `f`{.Agda}, so that they can be used for `ent`{.Agda} and for `keyʟ`{.Agda} alike.
<!--zh-->
关于树的事实对任意以公式为变元的函数 `f`{.Agda} 证明。子模块 `Parts`{.Agda} 为选定的 `f`{.Agda} 重新导出它们，使它们对 `ent`{.Agda} 和对 `keyʟ`{.Agda} 同样可用。
<!--ja-->
木についての事実は、論理式の任意の関数 `f`{.Agda} に対して証明されている。部分モジュール `Parts`{.Agda} は選んだ `f`{.Agda} に対してそれらを再公開し、`ent`{.Agda} にも `keyʟ`{.Agda} にも同じように使えるようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Parts (f : ∀ {m} → Formula S m → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Parts`{.Agda}) Opening the tree facts for `f`{.Agda} gives four membership facts. The first, `Parts.self`{.Agda}, says that the value `f φ`{.Agda} belongs to the tree of `φ`{.Agda}. The other three include the tree of each immediate subformula in the tree of the compound formula: one each for the left and the right subformula of a binary connective, and one for the single subformula of a quantifier.
<!--zh-->
**构造** (`Parts`{.Agda}) 为 `f`{.Agda} 打开关于树的事实，得到四条成员关系事实。第一条 `Parts.self`{.Agda} 说值 `f φ`{.Agda} 属于 `φ`{.Agda} 的树。其余三条说每个直接子公式的树包含于复合公式的树：二元联结词的左、右子公式各有一条，量词的唯一子公式有一条。
<!--ja-->
**構成** (`Parts`{.Agda}) `f`{.Agda} に対して木についての事実を開くと、四つの帰属の事実が得られる。一つ目の `Parts.self`{.Agda} は、値 `f φ`{.Agda} が `φ`{.Agda} の木に属することを述べる。残りの三つは、各直接の部分式の木が複合論理式の木に含まれることを述べる。二項結合子の左と右の部分式に一つずつ、量化子の唯一の部分式に一つである。
<!--/-->

```agda
    open TreeParts f public
```
</div>
</details>

<!--en-->
## Reading the table back

A member of a tree is the value of the function at some formula whose own tree lies inside the tree of `φ`{.Agda}. This is the inversion principle `tree-inv`{.Agda}, and its statement `Of f g φ x`{.Agda} allows the function for the member and the function for the inclusion to differ. Four instances are used below: the two uniform ones, and the two that mix the table with the slot and so let us pass from keys to entries and back.

**Construction** (`satTable-inv`{.Agda} `slot-inv`{.Agda} `slot-ent`{.Agda} `ent-slot`{.Agda})

- `satTable-inv`{.Agda} A member of the table is the entry of some formula whose table lies in the table of `φ`{.Agda}.
- `slot-inv`{.Agda} A member of the slot is the key of some formula whose slot lies in the slot of `φ`{.Agda}.
- `slot-ent`{.Agda} A member of the slot is the key of some formula whose table lies in the table of `φ`{.Agda}.
- `ent-slot`{.Agda} A member of the table is the entry of some formula whose slot lies in the slot of `φ`{.Agda}.
<!--zh-->
## 回读表

树的一个成员，是函数在某个公式处的值，而该公式自己的树包含于 `φ`{.Agda} 的树中。这就是反演原理 `tree-inv`{.Agda}，它的陈述 `Of f g φ x`{.Agda} 允许成员所用的函数与包含关系所用的函数不同。下面用到四个实例：两个统一的实例，以及两个把表与槽位混合的实例，后者使我们能从键过渡到条目，又能回来。

**构造** (`satTable-inv`{.Agda} `slot-inv`{.Agda} `slot-ent`{.Agda} `ent-slot`{.Agda})

- `satTable-inv`{.Agda} 表的成员是某个公式的条目，该公式的表包含于 `φ`{.Agda} 的表。
- `slot-inv`{.Agda} 槽位的成员是某个公式的键，该公式的槽位包含于 `φ`{.Agda} 的槽位。
- `slot-ent`{.Agda} 槽位的成员是某个公式的键，该公式的表包含于 `φ`{.Agda} 的表。
- `ent-slot`{.Agda} 表的成员是某个公式的条目，该公式的槽位包含于 `φ`{.Agda} 的槽位。
<!--ja-->
## 表を読み戻す

木の要素は、ある論理式での関数の値であり、その論理式自身の木は `φ`{.Agda} の木に含まれる。これが反転原理 `tree-inv`{.Agda} であり、その主張 `Of f g φ x`{.Agda} は、要素のための関数と包含のための関数が異なってよいとする。以下では四つの場合を使う。二つは同じ関数による場合、残りの二つは表とスロットを混ぜた場合で、鍵から項目へ、また戻ることを可能にする。

**構成** (`satTable-inv`{.Agda} `slot-inv`{.Agda} `slot-ent`{.Agda} `ent-slot`{.Agda})

- `satTable-inv`{.Agda} 表の要素は、ある論理式の項目であり、その論理式の表は `φ`{.Agda} の表に含まれる。
- `slot-inv`{.Agda} スロットの要素は、ある論理式の鍵であり、その論理式のスロットは `φ`{.Agda} のスロットに含まれる。
- `slot-ent`{.Agda} スロットの要素は、ある論理式の鍵であり、その論理式の表は `φ`{.Agda} の表に含まれる。
- `ent-slot`{.Agda} 表の要素は、ある論理式の項目であり、その論理式のスロットは `φ`{.Agda} のスロットに含まれる。
<!--/-->

```agda
  satTable-inv : ∀ {n} (φ : Formula S n) (x : V♯)
               → x ∈ᵗ (satTable φ) .fst → Of ent ent φ x
  satTable-inv = tree-inv ent ent
```

<!--en-->
The uniform instance for the slot has the same form with `keyʟ`{.Agda} in place of `ent`{.Agda}.
<!--zh-->
槽位的统一实例形式相同，只是以 `keyʟ`{.Agda} 代替 `ent`{.Agda}。
<!--ja-->
スロットについての同じ関数による場合は、`ent`{.Agda} の代わりに `keyʟ`{.Agda} を置いた同じ形である。
<!--/-->

```agda
  slot-inv : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (slot φ) .fst → Of keyʟ keyʟ φ x
  slot-inv = tree-inv keyʟ keyʟ
```

<!--en-->
In the first mixed instance, the member comes from the slot while the inclusion is read in the table.
<!--zh-->
在第一个混合实例中，成员取自槽位，而包含关系在表中读取。
<!--ja-->
最初の混合の場合では、要素はスロットからとり、包含は表で読む。
<!--/-->

```agda
  slot-ent : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (slot φ) .fst → Of keyʟ ent φ x
  slot-ent = tree-inv keyʟ ent
```

<!--en-->
The second mixed instance is the converse: the member comes from the table and the inclusion is read in the slot.
<!--zh-->
第二个混合实例相反：成员取自表，包含关系在槽位中读取。
<!--ja-->
二番目の混合の場合は逆で、要素は表からとり、包含はスロットで読む。
<!--/-->

```agda
  ent-slot : ∀ {n} (φ : Formula S n) (x : V♯)
           → x ∈ᵗ (satTable φ) .fst → Of ent keyʟ φ x
  ent-slot = tree-inv ent keyʟ
```

<!--en-->
## A key determines its entry

For the table to be a function from keys to sets, two formulas with the same key must have the same satisfaction set. The key records the arity and the code. When the arities agree and the codes agree, the formulas are equal, since the coding of formulas is injective, and so their satisfaction sets are equal. When the arities are known to be equal only by a path, the same argument is transported along that path. The two helper lemmas are private.

**Lemma** (`same`{.Agda}) Two formulas of the same arity with the same underlying code have the same satisfaction set. The code is an element of `S`{.Agda}, that is, a set with a certificate of constructibility. The certificate is a proposition, so `Σ≡Prop`{.Agda} turns the equality of underlying sets into an equality of codes, `LCode.⌜⌝-inj`{.Agda} turns that into an equality of the formulas, and `cong (Sat B)`{.Agda} finishes.
<!--zh-->
## 键决定它的条目

要使表成为从键到集合的函数，具有相同键的两个公式必须具有相同的满足集。键记录元数与码。当元数相同且码相同时，因为公式的编码是单射，这两个公式相等，因此它们的满足集相等。当元数只知道沿一条路径相等时，同一个论证沿这条路径传输。两条辅助引理是私有的。

**引理** (`same`{.Agda}) 元数相同且[底层]{.gloss}码相同的两个公式，具有相同的满足集。码是 `S`{.Agda} 的元素，也就是带有可构造性证书的集合。证书是命题，所以 `Σ≡Prop`{.Agda} 把[底层]{.gloss}集合的相等变成码的相等，`LCode.⌜⌝-inj`{.Agda} 再把它变成公式的相等，最后用 `cong (Sat B)`{.Agda} 即得。
<!--ja-->
## 鍵は項目を定める

表が鍵から集合への関数になるためには、同じ鍵をもつ二つの論理式が同じ充足集合をもたねばならない。鍵はアリティと符号を記録する。アリティが一致し符号が一致するなら、論理式の符号化が単射なので二つの論理式は等しく、したがって充足集合も等しい。アリティがパスによってのみ等しいと分かっているときは、同じ議論をそのパスに沿って輸送する。二つの補助補題は非公開である。

**補題** (`same`{.Agda}) アリティが同じで基礎となる符号が同じ二つの論理式は、同じ充足集合をもつ。符号は `S`{.Agda} の要素、すなわち構成可能性の証明書を伴う集合である。証明書は命題なので、`Σ≡Prop`{.Agda} が基礎となる集合の等式を符号の等式に変え、`LCode.⌜⌝-inj`{.Agda} がそれを論理式の等式に変え、最後に `cong (Sat B)`{.Agda} で終わる。
<!--/-->

```agda
  private
    same : ∀ {n} (ψ χ : Formula S n)
         → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ ⌝) .fst → Sat B ψ ≡ Sat B χ
    same ψ χ e =
      cong (Sat B) (LCode.⌜⌝-inj ψ χ (Σ≡Prop (λ v → (isL v) .snd) e))
```

<!--en-->
**Lemma** (`cross`{.Agda}) Two formulas of arities `n`{.Agda} and `m`{.Agda} with `n ≡ m`{.Agda} and the same underlying code have the same satisfaction set.
<!--zh-->
**引理** (`cross`{.Agda}) 元数分别为 `n`{.Agda} 与 `m`{.Agda}、满足 `n ≡ m`{.Agda} 且[底层]{.gloss}码相同的两个公式，具有相同的满足集。
<!--ja-->
**補題** (`cross`{.Agda}) アリティがそれぞれ `n`{.Agda} と `m`{.Agda} で、`n ≡ m`{.Agda} をみたし、基礎となる符号が同じ二つの論理式は、同じ充足集合をもつ。
<!--/-->

```agda
    cross : ∀ {n m} (ψ : Formula S n) (χ : Formula S m) → n ≡ m
          → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ ⌝) .fst → Sat B ψ ≡ Sat B χ
```

<!--en-->
**Proof** Path induction `J`{.Agda} on the equation `p`{.Agda} of arities reduces the statement to the case in which the second arity is `n`{.Agda} itself and `p`{.Agda} is `refl`{.Agda}. The lemma `same ψ`{.Agda} is exactly that case.
<!--zh-->
**证明** 对元数的等式 `p`{.Agda} 作路径归纳 `J`{.Agda}，把命题化归为第二个元数就是 `n`{.Agda} 本身、`p`{.Agda} 为 `refl`{.Agda} 的情形。引理 `same ψ`{.Agda} 恰是这一情形。
<!--ja-->
**証明** アリティの等式 `p`{.Agda} に関する経路帰納法 `J`{.Agda} により、主張は第二のアリティが `n`{.Agda} 自身で `p`{.Agda} が `refl`{.Agda} の場合に帰着する。補題 `same ψ`{.Agda} がちょうどその場合である。
<!--/-->

```agda
    cross {n} ψ χ p = J
      (λ m' p' → (χ' : Formula S m')
               → (LCode.⌜ ψ ⌝) .fst ≡ (LCode.⌜ χ' ⌝) .fst → Sat B ψ ≡ Sat B χ')
      (same ψ) p χ
```

<!--en-->
The two directions between the table and the slot come first. A key of the slot has an entry in the table, and the first component of an entry lies in the slot.

**Lemma** (`total`{.Agda}) For `x`{.Agda} in the slot of `φ`{.Agda}, there is, under a sheaf existential, a set `y`{.Agda} such that the pair of `x`{.Agda} and `y`{.Agda} is in the table of `φ`{.Agda}.
<!--zh-->
先看表与槽位之间的两个方向。槽位中的键在表中有条目，条目的第一分量落在槽位中。

**引理** (`total`{.Agda}) 对槽位中属于 `φ`{.Agda} 的 `x`{.Agda}，在层化存在量化之下，存在集合 `y`{.Agda}，使 `x`{.Agda} 与 `y`{.Agda} 的对属于 `φ`{.Agda} 的表。
<!--ja-->
まず表とスロットの間の二つの向きを示す。スロットの鍵は表に項目をもち、項目の第一成分はスロットに入る。

**補題** (`total`{.Agda}) `φ`{.Agda} のスロットに属する `x`{.Agda} に対し、層化存在量化の下で、`x`{.Agda} と `y`{.Agda} の対が `φ`{.Agda} の表に属するような集合 `y`{.Agda} が存在する。
<!--/-->

```agda
  total : ∀ {n} (φ : Formula S n) (x : V♯) → x ∈ᵗ (slot φ) .fst
        → ∥ (Σ[ y ∶ S ] (pr x (y .fst) ∈ᵗ (satTable φ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The instance `slot-ent`{.Agda} gives a formula `χ`{.Agda} with `x`{.Agda} equal to the key of `χ`{.Agda} and the table of `χ`{.Agda} included in the table of `φ`{.Agda}. It provides `χ`{.Agda} only under a sheaf existential, so the result is built with `map♯`{.Agda}. Take `y`{.Agda} to be `Sat B χ`{.Agda}.
<!--zh-->
**证明** 实例 `slot-ent`{.Agda} 给出公式 `χ`{.Agda}，使 `x`{.Agda} 等于 `χ`{.Agda} 的键，且 `χ`{.Agda} 的表包含于 `φ`{.Agda} 的表。它只在层化存在量化之下给出 `χ`{.Agda}，所以结果用 `map♯`{.Agda} 构造。取 `y`{.Agda} 为 `Sat B χ`{.Agda}。
<!--ja-->
**証明** 場合 `slot-ent`{.Agda} が論理式 `χ`{.Agda} を与え、`x`{.Agda} は `χ`{.Agda} の鍵に等しく、`χ`{.Agda} の表は `φ`{.Agda} の表に含まれる。それは `χ`{.Agda} を層化存在量化の下でしか与えないので、結果は `map♯`{.Agda} で作る。`y`{.Agda} を `Sat B χ`{.Agda} ととる。
<!--/-->

```agda
  total φ x h = map♯
    (λ { (m , χ , (q , incl)) → Sat B χ
```

<!--en-->
The entry of `χ`{.Agda} belongs to its own table by `Parts.self`{.Agda}, hence to the table of `φ`{.Agda} by the inclusion, and `prʟ-fst`{.Agda} converts the entry to the pair of the underlying sets. The equation `q`{.Agda} then replaces the key of `χ`{.Agda} by `x`{.Agda}.
<!--zh-->
`χ`{.Agda} 的条目由 `Parts.self`{.Agda} 属于它自己的表，再由包含关系属于 `φ`{.Agda} 的表，`prʟ-fst`{.Agda} 把条目换成[底层]{.gloss}集合的对。然后等式 `q`{.Agda} 把 `χ`{.Agda} 的键换成 `x`{.Agda}。
<!--ja-->
`χ`{.Agda} の項目は `Parts.self`{.Agda} によってそれ自身の表に属し、包含により `φ`{.Agda} の表に属し、`prʟ-fst`{.Agda} が項目を基礎となる集合の対に変える。そして等式 `q`{.Agda} が `χ`{.Agda} の鍵を `x`{.Agda} に置き換える。
<!--/-->

```agda
       , subst (λ w → pr w ((Sat B χ) .fst) ∈ᵗ (satTable φ) .fst) (sym q)
           (incl (pr ((keyʟ χ) .fst) ((Sat B χ) .fst))
             (subst (λ w → w ∈ᵗ (tree ent χ) .fst)
               (prʟ-fst (keyʟ χ) (Sat B χ)) (Parts.self ent χ))) })
```

<!--en-->
The sheaf existential is `slot-ent`{.Agda} applied to the membership `h`{.Agda} of `x`{.Agda} in the slot.
<!--zh-->
这个层化存在量化就是 `slot-ent`{.Agda} 作用于 `x`{.Agda} 属于槽位的成员关系 `h`{.Agda}。
<!--ja-->
この層化存在量化は、`x`{.Agda} のスロットへの所属 `h`{.Agda} に `slot-ent`{.Agda} を適用したものである。
<!--/-->

```agda
    (slot-ent φ x h)
```

<!--en-->
**Lemma** (`inSlot`{.Agda}) If the pair of `x`{.Agda} and `y`{.Agda} is in the table of `φ`{.Agda}, then `x`{.Agda} is in the slot of `φ`{.Agda}.
<!--zh-->
**引理** (`inSlot`{.Agda}) 若 `x`{.Agda} 与 `y`{.Agda} 的对属于 `φ`{.Agda} 的表，则 `x`{.Agda} 属于 `φ`{.Agda} 的槽位。
<!--ja-->
**補題** (`inSlot`{.Agda}) `x`{.Agda} と `y`{.Agda} の対が `φ`{.Agda} の表に属するなら、`x`{.Agda} は `φ`{.Agda} のスロットに属する。
<!--/-->

```agda
  inSlot : ∀ {n} (φ : Formula S n) (x y : V♯)
         → pr x y ∈ᵗ (satTable φ) .fst → x ∈ᵗ (slot φ) .fst
```

<!--en-->
**Proof** The goal is a truth value, so `recΩ`{.Agda} opens the sheaf existential in which the instance `ent-slot`{.Agda} writes the pair as the entry of some formula `χ`{.Agda} whose slot lies in the slot of `φ`{.Agda}.
<!--zh-->
**证明** 目标是真值，所以 `recΩ`{.Agda} 可以打开层化存在量化，在其中实例 `ent-slot`{.Agda} 把这个对写成某个公式 `χ`{.Agda} 的条目，`χ`{.Agda} 的槽位包含于 `φ`{.Agda} 的槽位。
<!--ja-->
**証明** 目標は真理値なので、`recΩ`{.Agda} が層化存在量化を開ける。その中で場合 `ent-slot`{.Agda} は対を、あるスロットが `φ`{.Agda} のスロットに含まれる論理式 `χ`{.Agda} の項目として書く。
<!--/-->

```agda
  inSlot φ x y h = recΩ (x ∈ (slot φ) .fst)
    (λ { (m , χ , (q , incl)) →
```

<!--en-->
By `pr-inj`{.Agda}, the first component `x`{.Agda} is the key of `χ`{.Agda}, and `Parts.self`{.Agda} places that key in the slot of `χ`{.Agda}, hence in the slot of `φ`{.Agda}.
<!--zh-->
由 `pr-inj`{.Agda}，第一分量 `x`{.Agda} 是 `χ`{.Agda} 的键，`Parts.self`{.Agda} 把这个键放进 `χ`{.Agda} 的槽位，从而放进 `φ`{.Agda} 的槽位。
<!--ja-->
`pr-inj`{.Agda} により第一成分 `x`{.Agda} は `χ`{.Agda} の鍵であり、`Parts.self`{.Agda} がその鍵を `χ`{.Agda} のスロットに、したがって `φ`{.Agda} のスロットに置く。
<!--/-->

```agda
      subst (λ w → w ∈ᵗ (slot φ) .fst)
        (sym (pr-inj (q ∙ prʟ-fst (keyʟ χ) (Sat B χ)) .fst))
        (incl ((keyʟ χ) .fst) (Parts.self keyʟ χ)) })
```

<!--en-->
The existential is `ent-slot`{.Agda} applied to the membership `h`{.Agda} of the pair in the table.
<!--zh-->
这个存在量化就是 `ent-slot`{.Agda} 作用于该对属于表的成员关系 `h`{.Agda}。
<!--ja-->
この存在量化は、対の表への所属 `h`{.Agda} に `ent-slot`{.Agda} を適用したものである。
<!--/-->

```agda
    (ent-slot φ (pr x y) h)
```

<!--en-->
**Lemma** (`key-determines`{.Agda}) If the keys of two formulas `ψ`{.Agda} and `χ`{.Agda}, of arities `n`{.Agda} and `m`{.Agda}, have the same underlying set, then `Sat B ψ ≡ Sat B χ`{.Agda}.
<!--zh-->
**引理** (`key-determines`{.Agda}) 若元数分别为 `n`{.Agda} 与 `m`{.Agda} 的两个公式 `ψ`{.Agda} 与 `χ`{.Agda} 的键具有相同的[底层]{.gloss}集合，则 `Sat B ψ ≡ Sat B χ`{.Agda}。
<!--ja-->
**補題** (`key-determines`{.Agda}) アリティがそれぞれ `n`{.Agda} と `m`{.Agda} の二つの論理式 `ψ`{.Agda} と `χ`{.Agda} の鍵が同じ基礎となる集合をもつなら、`Sat B ψ ≡ Sat B χ`{.Agda} である。
<!--/-->

```agda
  key-determines : ∀ {n m} (ψ : Formula S n) (χ : Formula S m)
                 → (keyʟ ψ) .fst ≡ (keyʟ χ) .fst → Sat B ψ ≡ Sat B χ
```

<!--en-->
**Proof** The equation of keys, converted by `prʟ-fst`{.Agda} into an equation of pairs `q`{.Agda}, is split by `pr-inj`{.Agda}. Its first component identifies the numerals of the arities, which gives `n ≡ m`{.Agda} by `numeralL-fst`{.Agda} and `#-inj′`{.Agda}, and its second component is the equation of codes. The lemma `cross`{.Agda} finishes.
<!--zh-->
**证明** 键的等式经 `prʟ-fst`{.Agda} 换成对的等式 `q`{.Agda}，再由 `pr-inj`{.Agda} 拆开。它的第一分量等同两个元数的数码，由 `numeralL-fst`{.Agda} 与 `#-inj′`{.Agda} 得到 `n ≡ m`{.Agda}；第二分量是码的等式。最后由引理 `cross`{.Agda} 即得。
<!--ja-->
**証明** 鍵の等式は `prʟ-fst`{.Agda} によって対の等式 `q`{.Agda} に変えられ、`pr-inj`{.Agda} で分解される。その第一成分はアリティの数項を同一視し、`numeralL-fst`{.Agda} と `#-inj′`{.Agda} により `n ≡ m`{.Agda} を与え、第二成分は符号の等式である。補題 `cross`{.Agda} で終わる。
<!--/-->

```agda
  key-determines {n} {m} ψ χ e = cross ψ χ
    (#-inj′ (sym (numeralL-fst n) ∙ pr-inj q .fst ∙ numeralL-fst m))
    (pr-inj q .snd)
    where
```

<!--en-->
The auxiliary equation `q`{.Agda} between the two pairs is obtained from the hypothesis by rewriting both keys with `prʟ-fst`{.Agda}.
<!--zh-->
辅助等式 `q`{.Agda} 是两个对之间的等式，由假设用 `prʟ-fst`{.Agda} 改写两个键而得。
<!--ja-->
補助の等式 `q`{.Agda} は二つの対の間の等式であり、仮定の二つの鍵を `prʟ-fst`{.Agda} で書き換えて得る。
<!--/-->

```agda
    q : pr ((numeralL n) .fst) ((LCode.⌜ ψ ⌝) .fst)
      ≡ pr ((numeralL m) .fst) ((LCode.⌜ χ ⌝) .fst)
    q = sym (prʟ-fst (numeralL n) LCode.⌜ ψ ⌝)
      ∙ e ∙ prʟ-fst (numeralL m) LCode.⌜ χ ⌝
```

<!--en-->
**Lemma** (`entry-out`{.Agda}) The table is single-valued: if the pair of the key of `ψ`{.Agda} and a set `y`{.Agda} is in the table of `φ`{.Agda}, then `y`{.Agda} is the underlying set of `Sat B ψ`{.Agda}.
<!--zh-->
**引理** (`entry-out`{.Agda}) 表是单值的：若 `ψ`{.Agda} 的键与集合 `y`{.Agda} 的对属于 `φ`{.Agda} 的表，则 `y`{.Agda} 是 `Sat B ψ`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
**補題** (`entry-out`{.Agda}) 表は一価である。`ψ`{.Agda} の鍵と集合 `y`{.Agda} の対が `φ`{.Agda} の表に属するなら、`y`{.Agda} は `Sat B ψ`{.Agda} の基礎となる集合である。
<!--/-->

```agda
  entry-out : ∀ {n m} (φ : Formula S n) (ψ : Formula S m) (y : V♯)
            → pr ((keyʟ ψ) .fst) y ∈ᵗ (satTable φ) .fst
            → y ≡ (Sat B ψ) .fst
```

<!--en-->
**Proof** By `satTable-inv`{.Agda}, the pair is the entry of some formula `χ`{.Agda}. The injectivity of pairing gives that the key of `ψ`{.Agda} equals the key of `χ`{.Agda}, and that `y`{.Agda} is the underlying set of `Sat B χ`{.Agda}. By `key-determines`{.Agda}, `Sat B ψ`{.Agda} equals `Sat B χ`{.Agda}, so `y`{.Agda} is the underlying set of `Sat B ψ`{.Agda}. The goal is the equality truth value `PathΩ`{.Agda}, so `recΩ`{.Agda} opens the sheaf existential.
<!--zh-->
**证明** 由 `satTable-inv`{.Agda}，这个对是某个公式 `χ`{.Agda} 的条目。配对的单射性给出 `ψ`{.Agda} 的键等于 `χ`{.Agda} 的键，且 `y`{.Agda} 是 `Sat B χ`{.Agda} 的[底层]{.gloss}集合。由 `key-determines`{.Agda}，`Sat B ψ`{.Agda} 等于 `Sat B χ`{.Agda}，所以 `y`{.Agda} 是 `Sat B ψ`{.Agda} 的[底层]{.gloss}集合。目标是相等的真值 `PathΩ`{.Agda}，所以 `recΩ`{.Agda} 可以打开这个层化存在量化。
<!--ja-->
**証明** `satTable-inv`{.Agda} により、対はある論理式 `χ`{.Agda} の項目である。対の単射性から、`ψ`{.Agda} の鍵は `χ`{.Agda} の鍵に等しく、`y`{.Agda} は `Sat B χ`{.Agda} の基礎となる集合である。`key-determines`{.Agda} により `Sat B ψ`{.Agda} は `Sat B χ`{.Agda} に等しいので、`y`{.Agda} は `Sat B ψ`{.Agda} の基礎となる集合である。目標は等式の真理値 `PathΩ`{.Agda} なので、`recΩ`{.Agda} が層化存在量化を開ける。
<!--/-->

```agda
  entry-out φ ψ y h = recΩ (PathΩ y ((Sat B ψ) .fst))
    (λ { (m , χ , (q , _)) →
      let r = pr-inj (q ∙ prʟ-fst (keyʟ χ) (Sat B χ)) in
      r .snd ∙ cong (λ p → p .fst) (sym (key-determines ψ χ (r .fst))) })
    (satTable-inv φ (pr ((keyʟ ψ) .fst) y) h)
```

<!--en-->
**Lemma** (`entry-in`{.Agda}) The entry of `φ`{.Agda} belongs to its own table. This is `Parts.self`{.Agda} for `ent`{.Agda}, with `prʟ-fst`{.Agda} converting the entry into the pair of the key and the satisfaction set.
<!--zh-->
**引理** (`entry-in`{.Agda}) `φ`{.Agda} 的条目属于它自己的表。这是对 `ent`{.Agda} 用 `Parts.self`{.Agda}，再由 `prʟ-fst`{.Agda} 把条目换成键与满足集的对。
<!--ja-->
**補題** (`entry-in`{.Agda}) `φ`{.Agda} の項目はそれ自身の表に属する。これは `ent`{.Agda} についての `Parts.self`{.Agda} であり、`prʟ-fst`{.Agda} が項目を鍵と充足集合の対に変える。
<!--/-->

```agda
  entry-in : ∀ {n} (φ : Formula S n)
           → pr ((keyʟ φ) .fst) ((Sat B φ) .fst) ∈ᵗ (satTable φ) .fst
  entry-in φ = subst (λ w → w ∈ᵗ (satTable φ) .fst)
    (prʟ-fst (keyʟ φ) (Sat B φ)) (Parts.self ent φ)
```

</div>
</details>

<!--en-->
## Reading a key

A key that is known to have the form `pr ar (pr (# k) p)`{.Agda} came from a formula with a particular constructor. The converse of coding, based on the tag and the payload of a formula, recovers it.

**Lemma** (`keyʟ-shape`{.Agda}) If the key of `ψ`{.Agda} is `pr ar (pr (# k) p)`{.Agda}, then `ψ`{.Agda} matches the constructor tag `k`{.Agda}, the numeral of its arity is `ar`{.Agda}, and its payload is `p`{.Agda}.
<!--zh-->
## 读取键

已知形如 `pr ar (pr (# k) p)`{.Agda} 的键，来自一个具有确定构造子的公式。基于公式的标签与载荷的编码逆向读取，可以把它复原出来。

**引理** (`keyʟ-shape`{.Agda}) 若 `ψ`{.Agda} 的键是 `pr ar (pr (# k) p)`{.Agda}，则 `ψ`{.Agda} 与构造子标签 `k`{.Agda} 匹配，其元数的数码是 `ar`{.Agda}，其载荷是 `p`{.Agda}。
<!--ja-->
## 鍵を読む

形が `pr ar (pr (# k) p)`{.Agda} だと分かっている鍵は、特定の構成子をもつ論理式から来たものである。論理式のタグとペイロードに基づく符号化の逆が、それを復元する。

**補題** (`keyʟ-shape`{.Agda}) `ψ`{.Agda} の鍵が `pr ar (pr (# k) p)`{.Agda} なら、`ψ`{.Agda} は構成子のタグ `k`{.Agda} に適合し、そのアリティの数項は `ar`{.Agda} であり、そのペイロードは `p`{.Agda} である。
<!--/-->

```agda
keyʟ-shape : ∀ {m} (ψ : Formula S m) (k : ℕ) (ar p : V♯)
           → (keyʟ ψ) .fst ≡ pr ar (pr (# k) p)
           → LCode.Match k ψ
           × ((# m ≡ ar) × ((LCode.payOf ψ) .fst ≡ p))
```

<!--en-->
**Proof** The match is the canonical match `LCode.matches ψ`{.Agda}, transported along the equation `tag≡`{.Agda} of tags. The remaining two components are the equation of arities, from the first component of the pair equation `e'`{.Agda}, and the equation of payloads, from the second component of `inner`{.Agda}.
<!--zh-->
**证明** 匹配取典范匹配 `LCode.matches ψ`{.Agda}，沿标签的等式 `tag≡`{.Agda} 传输。其余两个分量是：元数的等式，取自对等式 `e'`{.Agda} 的第一分量；载荷的等式，取自 `inner`{.Agda} 的第二分量。
<!--ja-->
**証明** 適合は正準の適合 `LCode.matches ψ`{.Agda} をタグの等式 `tag≡`{.Agda} に沿って輸送したものである。残る二つの成分は、対の等式 `e'`{.Agda} の第一成分からのアリティの等式と、`inner`{.Agda} の第二成分からのペイロードの等式である。
<!--/-->

```agda
keyʟ-shape {m} ψ k ar p e =
    subst (λ j → LCode.Match j ψ) tag≡ (LCode.matches ψ)
  , ( sym (numeralL-fst m) ∙ pr-inj e' .fst
    , pr-inj inner .snd )
  where
```

<!--en-->
The pair equation `e'`{.Agda} rewrites the key of `ψ`{.Agda} by `prʟ-fst`{.Agda} as the pair of the arity numeral and the code, and compares it with the given form.
<!--zh-->
对等式 `e'`{.Agda} 用 `prʟ-fst`{.Agda} 把 `ψ`{.Agda} 的键改写成元数数码与码的对，并与给定的形式比较。
<!--ja-->
対の等式 `e'`{.Agda} は、`ψ`{.Agda} の鍵を `prʟ-fst`{.Agda} でアリティの数項と符号の対に書き換え、与えられた形と比べる。
<!--/-->

```agda
  e' : pr ((numeralL m) .fst) ((LCode.⌜ ψ ⌝) .fst) ≡ pr ar (pr (# k) p)
  e' = sym (prʟ-fst (numeralL m) LCode.⌜ ψ ⌝) ∙ e
```

<!--en-->
Splitting the code of `ψ`{.Agda} as a tag and a payload by `LCode.shape ψ`{.Agda} isolates the equation `inner`{.Agda} between the tagged payload of `ψ`{.Agda} and `pr (# k) p`{.Agda}.
<!--zh-->
用 `LCode.shape ψ`{.Agda} 把 `ψ`{.Agda} 的码拆成标签与载荷，就得到 `ψ`{.Agda} 的带标签载荷与 `pr (# k) p`{.Agda} 之间的等式 `inner`{.Agda}。
<!--ja-->
`LCode.shape ψ`{.Agda} で `ψ`{.Agda} の符号をタグとペイロードに分けると、`ψ`{.Agda} のタグ付きペイロードと `pr (# k) p`{.Agda} の間の等式 `inner`{.Agda} が分離される。
<!--/-->

```agda
  inner : pr ((numeralL (LCode.tagOf ψ)) .fst) ((LCode.payOf ψ) .fst)
        ≡ pr (# k) p
  inner = sym (prʟ-fst (numeralL (LCode.tagOf ψ)) (LCode.payOf ψ))
        ∙ sym (cong (λ p → p .fst) (LCode.shape ψ))
        ∙ pr-inj e' .snd
```

<!--en-->
The first component of `inner`{.Agda} identifies the numeral of the tag of `ψ`{.Agda} with `# k`{.Agda}, and `#-inj′`{.Agda} turns it into the equation `tag≡`{.Agda} of the tags.
<!--zh-->
`inner`{.Agda} 的第一分量把 `ψ`{.Agda} 的标签的数码等同于 `# k`{.Agda}，`#-inj′`{.Agda} 再把它变成标签的等式 `tag≡`{.Agda}。
<!--ja-->
`inner`{.Agda} の第一成分が `ψ`{.Agda} のタグの数項を `# k`{.Agda} と同一視し、`#-inj′`{.Agda} がそれをタグの等式 `tag≡`{.Agda} に変える。
<!--/-->

```agda
  tag≡ : LCode.tagOf ψ ≡ k
  tag≡ = #-inj′ (sym (numeralL-fst (LCode.tagOf ψ)) ∙ pr-inj inner .fst)
```
