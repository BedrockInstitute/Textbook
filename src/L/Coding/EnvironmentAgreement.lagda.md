```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Environment sets, read inside the model
<!--zh-->
# 在模型内部读取环境集
<!--ja-->
# モデル内部での環境集合の読み取り
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that the formula `envSetAt`{.Agda}, which describes a set of environments by its members, agrees with the constructed set `envSet`{.Agda}. A set that satisfies the description has exactly the members of `envSet`{.Agda}, and `envSet`{.Agda} itself satisfies the description. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明按成员描述环境集的公式 `envSetAt`{.Agda} 与所构造的集合 `envSet`{.Agda} 相一致：满足该描述的集合，其成员恰是 `envSet`{.Agda} 的成员；而 `envSet`{.Agda} 自身也满足该描述。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、環境の集合をその要素で記述する論理式 `envSetAt`{.Agda} が、構成された集合 `envSet`{.Agda} と一致することを証明する。この記述を満たす集合の要素は `envSet`{.Agda} の要素にちょうど一致し、`envSet`{.Agda} 自身もこの記述を満たす。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.EnvironmentAgreement {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #_ )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ω♯⁺r
  using ( envSetAt; extAt-out; extAt-in; extAt-in-both; numL )
open import L.Coding.EnvironmentSet {ℓ} Ω♯⁺r
  using ( envSet; envSet-in; envSet-out; envS; envOver; module Recover )
```

<!--en-->
## Two descriptions of the set of environments

The constructed set `envSet B m`{.Agda} has as members the graphs of the environments of length `m`{.Agda} with values in `B`{.Agda}, and it was built with its membership proved from the outside. The formula `envSetAt Ei di bi`{.Agda}, on the other hand, speaks from the inside. It says of the set held in the slot `Ei`{.Agda} of an ambient environment that its members are exactly the sets for which the environment clause `envOverAt`{.Agda} holds, where the length slot `di`{.Agda} holds the numeral of the length and the base slot `bi`{.Agda} holds the base set. A clause that binds its own base and length refers to the environment set through such a formula, so the formula and the construction must say the same thing. We prove that they do, in two directions: a set that satisfies the description has exactly the members of `envSet B m`{.Agda}, and `envSet B m`{.Agda} itself satisfies the description.

Two structures interpret the language, the hierarchy `𝒮ᵥ`{.Agda} and its restriction `𝒮ʟ`{.Agda} to the constructible sets, named by the class `isL`{.Agda}. The class is transitive by `isL-trans`{.Agda}, and the absoluteness module is instantiated at it, so that satisfaction `_⊨_`{.Agda} is read in the constructible universe, where every formula of this chapter lives. Membership in the hierarchy is `x ∈ᵗ y`{.Agda}.
<!--zh-->
## 环境之集的两种描述

所构造的集合 `envSet B m`{.Agda} 以长度为 `m`{.Agda}、取值于 `B`{.Agda} 的环境的图为成员，它的成员关系是从外部证明的。公式 `envSetAt Ei di bi`{.Agda} 则从内部发言。它对外围环境的槽位 `Ei`{.Agda} 所存的集合断言：其成员恰是使环境子句 `envOverAt`{.Agda} 成立的那些集合，其中长度槽位 `di`{.Agda} 存长度的数码，基槽位 `bi`{.Agda} 存基集。一条约束自己的基与长度的子句，通过这样一条公式来指称环境集，所以公式与构造必须说同一件事。我们分两个方向证明它们确实如此：满足该描述的集合恰有 `envSet B m`{.Agda} 的成员，而 `envSet B m`{.Agda} 自身也满足该描述。

有两个结构解释这门语言：累积层级 `𝒮ᵥ`{.Agda} 及其对可构造集合的限制 `𝒮ʟ`{.Agda}，后者由类 `isL`{.Agda} 命名。该类的传递性由 `isL-trans`{.Agda} 给出，绝对性模块在它上面实例化，于是满足关系 `_⊨_`{.Agda} 在可构造宇宙中读出，本章的每条公式都位于其中。累积层级中的成员关系写作 `x ∈ᵗ y`{.Agda}。
<!--ja-->
## 環境の集合の二つの記述

構成された集合 `envSet B m`{.Agda} は、長さ `m`{.Agda} で値が `B`{.Agda} にある環境のグラフを要素とし、その帰属は外から証明された。一方、論理式 `envSetAt Ei di bi`{.Agda} は内側から語る。それは周囲の環境のスロット `Ei`{.Agda} が保持する集合について、その要素がちょうど環境の節 `envOverAt`{.Agda} が成り立つ集合であると述べる。ここで長さのスロット `di`{.Agda} は長さの数項を、基底のスロット `bi`{.Agda} は基底集合を保持する。自分の基底と長さを束縛する節は、環境の集合をそのような論理式を通して参照するので、論理式と構成は同じことを述べなければならない。二つの向きでそうであることを示す。この記述を満たす集合は `envSet B m`{.Agda} の要素をちょうど要素とし、`envSet B m`{.Agda} 自身もこの記述を満たす。

二つの構造が言語を解釈する。階層 `𝒮ᵥ`{.Agda} と、構成可能集合への制限 `𝒮ʟ`{.Agda} で、後者はクラス `isL`{.Agda} で名指される。このクラスは `isL-trans`{.Agda} により推移的で、絶対性のモジュールをそれに対して具体化するので、充足関係 `_⊨_`{.Agda} は構成可能宇宙で読まれ、本章のすべての論理式はそこにある。階層での帰属関係は `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
**Definition** (`nn`{.Agda}) The length slot is filled by a numeral, and the numeral must itself be an element of the constructible universe. The helper `nn j`{.Agda} forms it: the numeral `# j`{.Agda} of the hierarchy paired with the proof `numL j`{.Agda} that it is constructible. The helper is private.
<!--zh-->
**定义** (`nn`{.Agda}) 长度槽位由数码填入，而数码本身必须是可构造宇宙的元素。辅助函数 `nn j`{.Agda} 构成它：[层级]{.term-ref #hierarchy}的数码 `# j`{.Agda} 连同它可构造的证明 `numL j`{.Agda}。该辅助函数是私有的。
<!--ja-->
**定義** (`nn`{.Agda}) 長さのスロットは数項で満たされ、その数項自身が構成可能宇宙の要素でなければならない。補助関数 `nn j`{.Agda} がそれを作る。階層の数項 `# j`{.Agda} と、それが構成可能であるという証明 `numL j`{.Agda} の組である。補助関数は非公開である。
<!--/-->

```agda
private
  nn : ℕ → S
  nn j = # j , numL j
```

<!--en-->
## From the description to membership

The first module collects the data of one instance of the question. The set `B`{.Agda} is the base, `γ`{.Agda} is an ambient environment of length `k`{.Agda}, and three of its slots are named: `Ei`{.Agda} holds the candidate set, `di`{.Agda} holds the numeral of the length, and `bi`{.Agda} holds the base. The equations `qd`{.Agda} and `qb`{.Agda} say that these two slots are really filled by the numeral of `m`{.Agda} and by `B`{.Agda}, and `hE`{.Agda} says that `γ`{.Agda} satisfies the description with the set slot at `Ei`{.Agda}. Under these data, the set at `Ei`{.Agda} and `envSet B m`{.Agda} have the same members. Both directions run on the same two ingredients, the recovery module `Recover`{.Agda} and the transport lemma `envOverAt-transport`{.Agda}. The recovery reads an environment off the four clauses of `envOverAt`{.Agda} and identifies the set it came from with the canonical graph of that environment. The transport carries a satisfaction of the clause between environments whose named slots agree.
<!--zh-->
## 从描述到成员关系

第一个模块汇集该问题的一个实例的数据。集合 `B`{.Agda} 是基，`γ`{.Agda} 是长度为 `k`{.Agda} 的外围环境，它的三个槽位有名字：`Ei`{.Agda} 存候选集合，`di`{.Agda} 存长度的数码，`bi`{.Agda} 存基。等式 `qd`{.Agda} 与 `qb`{.Agda} 说明这两个槽位确实被 `m`{.Agda} 的数码和 `B`{.Agda} 填入，`hE`{.Agda} 说明 `γ`{.Agda} 满足集合槽位在 `Ei`{.Agda} 的描述。在这些数据之下，`Ei`{.Agda} 处的集合与 `envSet B m`{.Agda} 有相同的成员。两个方向用的是同样的两样材料：恢复模块 `Recover`{.Agda} 与传输引理 `envOverAt-transport`{.Agda}。恢复从 `envOverAt`{.Agda} 的四条子句读出一个环境，并把它所来自的集合等同于该环境的典范图。传输则在命名的槽位一致的环境之间搬运子句的满足关系。
<!--ja-->
## 記述から帰属へ

最初のモジュールは、問いの一つの場合のデータを集める。集合 `B`{.Agda} は基底、`γ`{.Agda} は長さ `k`{.Agda} の周囲の環境で、そのうち三つのスロットに名前がある。`Ei`{.Agda} は候補の集合を、`di`{.Agda} は長さの数項を、`bi`{.Agda} は基底を保持する。等式 `qd`{.Agda} と `qb`{.Agda} は、この二つのスロットが実際に `m`{.Agda} の数項と `B`{.Agda} で満たされていることを述べ、`hE`{.Agda} は `γ`{.Agda} が `Ei`{.Agda} の集合のスロットをもつ記述を充足することを述べる。これらのデータのもとで、`Ei`{.Agda} の集合と `envSet B m`{.Agda} は同じ要素をもつ。二つの向きは、同じ二つの材料、復元のモジュール `Recover`{.Agda} と輸送の補題 `envOverAt-transport`{.Agda} の上で進む。復元は `envOverAt`{.Agda} の四つの節から環境を読み取り、それが来た集合をその環境の正準グラフと同一視する。輸送は、名指されたスロットが一致する環境の間で、節の充足を運ぶ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ambient (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  (hE : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`into`{.Agda}) Every member `z`{.Agda} of the set named at `Ei`{.Agda} is a member of `envSet B m`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) `Ei`{.Agda} 处的集合的每个成员 `z`{.Agda}，都是 `envSet B m`{.Agda} 的成员。
<!--ja-->
**補題** (`into`{.Agda}) `Ei`{.Agda} の集合の各要素 `z`{.Agda} は、`envSet B m`{.Agda} の要素である。
<!--/-->

```agda
  into : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
       → z .fst ∈ᵗ (envSet B m) .fst
```

<!--en-->
**Proof** The description applies at the member `z`{.Agda}. It yields the environment clause over the environment extended by `z`{.Agda}, in which the set slot is the new first entry and the length and base slots are shifted past it. This is the satisfaction `ov`{.Agda} below. The recovery module reads off `ov`{.Agda} an environment `g`{.Agda} whose canonical graph is `z`{.Agda} itself, by `Recover.recovers`{.Agda}. The constructed set contains the canonical graph of every environment, by `envSet-in`{.Agda}, and transporting along the recovered equation puts `z`{.Agda} into `envSet B m`{.Agda}.
<!--zh-->
**证明** 描述作用于成员 `z`{.Agda}。它给出在被 `z`{.Agda} 扩张的环境上的环境子句，其中集合槽位是新的首项，长度与基槽位后移一位。这就是下面的满足关系 `ov`{.Agda}。恢复模块从 `ov`{.Agda} 读出一个环境 `g`{.Agda}，其典范图由 `Recover.recovers`{.Agda} 就是 `z`{.Agda} 本身。所构造的集合由 `envSet-in`{.Agda} 含有每个环境的典范图，沿恢复得到的等式传输，就把 `z`{.Agda} 放进 `envSet B m`{.Agda}。
<!--ja-->
**証明** 記述は要素 `z`{.Agda} に適用される。それは `z`{.Agda} で拡張された環境の上の環境の節を与え、その中で集合のスロットは新しい先頭の項であり、長さと基底のスロットはその分だけずれる。これが下の充足 `ov`{.Agda} である。復元のモジュールが `ov`{.Agda} から環境 `g`{.Agda} を読み取り、その正準グラフは `Recover.recovers`{.Agda} により `z`{.Agda} 自身である。構成された集合は `envSet-in`{.Agda} によりすべての環境の正準グラフを含み、復元された等式に沿って輸送すると `z`{.Agda} が `envSet B m`{.Agda} に入る。
<!--/-->

```agda
  into z hz = subst (λ w → w ∈ᵗ (envSet B m) .fst)
    (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    where
```

<!--en-->
The satisfaction `ov`{.Agda} is obtained from the hypothesis `hE`{.Agda} by `extAt-out`{.Agda}, applied to the member `z`{.Agda}.
<!--zh-->
满足关系 `ov`{.Agda} 由假设 `hE`{.Agda} 经 `extAt-out`{.Agda} 作用于成员 `z`{.Agda} 得到。
<!--ja-->
充足 `ov`{.Agda} は、仮定 `hE`{.Agda} に `extAt-out`{.Agda} を要素 `z`{.Agda} について適用して得る。
<!--/-->

```agda
    ov : ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
    ov = extAt-out Ei (envOverAt zero (suc di) (suc bi)) γ hE z hz
```

<!--en-->
**Lemma** (`outof`{.Agda}) Every member `z`{.Agda} of `envSet B m`{.Agda} is a member of the set named at `Ei`{.Agda}.
<!--zh-->
**引理** (`outof`{.Agda}) `envSet B m`{.Agda} 的每个成员 `z`{.Agda}，都是 `Ei`{.Agda} 处集合的成员。
<!--ja-->
**補題** (`outof`{.Agda}) `envSet B m`{.Agda} の各要素 `z`{.Agda} は、`Ei`{.Agda} の集合の要素である。
<!--/-->

```agda
  outof : (z : S) → z .fst ∈ᵗ (envSet B m) .fst
        → z .fst ∈ᵗ (lookup Ei γ) .fst
```

<!--en-->
**Proof** Membership in the constructed set hands over only a sheaf existential: an environment `g`{.Agda} whose canonical graph is `z`{.Agda}, by `envSet-out`{.Agda}. The goal is a membership truth value, so `recΩ`{.Agda} opens the existential. The canonical environment of `g`{.Agda} satisfies the environment clause by `envOver`{.Agda}, in the environment whose three slots hold `B`{.Agda}, the numeral of `m`{.Agda}, and its graph. The transport lemma moves this satisfaction to the extended environment `z ∷ γ`{.Agda} along three equations, reading the graph as `z`{.Agda}, the numeral as the entry at `di`{.Agda}, and `B`{.Agda} as the entry at `bi`{.Agda}. The description then applies in its inward direction, by `extAt-in`{.Agda}, and concludes that `z`{.Agda} belongs to the set at `Ei`{.Agda}.
<!--zh-->
**证明** 构造集合的成员关系只交出层化存在量化，即由 `envSet-out`{.Agda} 得到的、典范图为 `z`{.Agda} 的环境 `g`{.Agda}。目标是成员关系的真值，所以 `recΩ`{.Agda} 可以打开这个存在量化。`g`{.Agda} 的典范环境由 `envOver`{.Agda} 满足环境子句，其环境的三个槽位存着 `B`{.Agda}、`m`{.Agda} 的数码和它的图。传输引理沿三条等式把这个满足关系移到扩张后的环境 `z ∷ γ`{.Agda}，把图读作 `z`{.Agda}，把数码读作 `di`{.Agda} 处的项，把 `B`{.Agda} 读作 `bi`{.Agda} 处的项。然后描述以向内的方向 (`extAt-in`{.Agda}) 作用，得出 `z`{.Agda} 属于 `Ei`{.Agda} 处的集合。
<!--ja-->
**証明** 構成された集合への帰属は、`envSet-out`{.Agda} により、正準グラフが `z`{.Agda} である環境 `g`{.Agda} という層化存在量化しか渡さない。目標は帰属の真理値なので、`recΩ`{.Agda} が存在量化を開ける。`g`{.Agda} の正準環境は `envOver`{.Agda} により環境の節を充足し、その環境の三つのスロットは `B`{.Agda}、`m`{.Agda} の数項、そのグラフを保持する。輸送の補題は三つの等式に沿って、この充足を拡張された環境 `z ∷ γ`{.Agda} へ移し、グラフを `z`{.Agda} と、数項を `di`{.Agda} の項と、`B`{.Agda} を `bi`{.Agda} の項と読む。そこで記述が内向きに、`extAt-in`{.Agda} により適用され、`z`{.Agda} が `Ei`{.Agda} の集合に属することが得られる。
<!--/-->

```agda
  outof z hz = recΩ (z .fst ∈ (lookup Ei γ) .fst)
    (λ { (g , eg) →
      extAt-in Ei (envOverAt zero (suc di) (suc bi)) γ hE z
        (envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
          (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
          (sym eg) (sym qd) (sym qb)
          (envOver B g)) })
    (envSet-out B m z hz)
```

</div>
</details>

<!--en-->
## The constructed set satisfies the description

The second module turns the agreement around and asks whether the constructed set itself satisfies the description. This is what a clause needs when it binds its own base and length and fills its slots with constructed data. The module assumes no satisfaction hypothesis. Its three equations say that the set slot holds the constructed set `envSet B m`{.Agda}, the length slot holds the numeral of `m`{.Agda}, and the base slot holds `B`{.Agda}, and from these alone the description at `γ`{.Agda} is proved.
<!--zh-->
## 所构造的集合满足该描述

第二个模块把一致性倒过来，问所构造的集合自身是否满足该描述。一条约束自己的基与长度的子句，用构造出来的数据填入自己的槽位时，需要的就是这一点。该模块不假设任何满足关系。它的三个等式说明集合槽位存着所构造的集合 `envSet B m`{.Agda}，长度槽位存着 `m`{.Agda} 的数码，基槽位存着 `B`{.Agda}，仅由这些就证明了 `γ`{.Agda} 处的描述。
<!--ja-->
## 構成された集合が記述を充足する

二つ目のモジュールは一致を逆向きにして、構成された集合自身が記述を充足するかを問う。自分の基底と長さを束縛する節が、構成されたデータでスロットを満たすとき、必要になるのはこれである。このモジュールは充足の仮定を置かない。三つの等式は、集合のスロットが構成された集合 `envSet B m`{.Agda} を、長さのスロットが `m`{.Agda} の数項を、基底のスロットが `B`{.Agda} を保持することを述べ、これだけから `γ`{.Agda} での記述を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AmbientHolds (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qE : (lookup Ei γ) .fst ≡ (envSet B m) .fst)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`holds`{.Agda}) The environment `γ`{.Agda} satisfies `envSetAt Ei di bi`{.Agda}. The description is an extensional one, built by `extAt`{.Agda}, and it is a conjunction of two universally quantified implications. They are proved separately as `fwd`{.Agda} and `bwd`{.Agda} and joined by `extAt-in-both`{.Agda}.
<!--zh-->
**引理** (`holds`{.Agda}) 环境 `γ`{.Agda} 满足 `envSetAt Ei di bi`{.Agda}。该描述是外延式的，由 `extAt`{.Agda} 构造，是两个全称量化的蕴涵的合取。它们分别作为 `fwd`{.Agda} 与 `bwd`{.Agda} 证明，再由 `extAt-in-both`{.Agda} 合并。
<!--ja-->
**補題** (`holds`{.Agda}) 環境 `γ`{.Agda} は `envSetAt Ei di bi`{.Agda} を充足する。この記述は外延的で `extAt`{.Agda} によって作られ、二つの全称量化された含意の連言である。それらは `fwd`{.Agda} と `bwd`{.Agda} として別々に証明され、`extAt-in-both`{.Agda} で結ばれる。
<!--/-->

```agda
  holds : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯
  holds = extAt-in-both Ei (envOverAt zero (suc di) (suc bi)) γ fwd bwd
    where
```

<!--en-->
The forward implication is the producing direction: every member of the constructed set satisfies the environment clause over the extended environment.
<!--zh-->
正向蕴涵是产生性的方向：所构造的集合的每个成员，都在扩张后的环境上满足环境子句。
<!--ja-->
順方向の含意は生成の向きである。構成された集合の各要素は、拡張された環境の上で環境の節を充足する。
<!--/-->

```agda
    fwd : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
        → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
```

<!--en-->
**Proof** For the forward implication, let `z`{.Agda} belong to the set at `Ei`{.Agda}. By the equation `qE`{.Agda}, it belongs to `envSet B m`{.Agda}, and `envSet-out`{.Agda} provides, under a sheaf existential, an environment `g`{.Agda} whose canonical graph is `z`{.Agda}. The goal is a satisfaction, which is a truth value, so `recΩ`{.Agda} opens the existential. The canonical environment satisfies the clause by `envOver`{.Agda}, and `envOverAt-transport`{.Agda} moves that satisfaction to `z ∷ γ`{.Agda} along the three equations, exactly as in the proof of `outof`{.Agda}.
<!--zh-->
**证明** 对于正向蕴涵，设 `z`{.Agda} 属于 `Ei`{.Agda} 处的集合。由等式 `qE`{.Agda}，它属于 `envSet B m`{.Agda}，`envSet-out`{.Agda} 在层化存在量化之下给出环境 `g`{.Agda}，其典范图是 `z`{.Agda}。目标是满足关系，也就是真值，所以 `recΩ`{.Agda} 可以打开这个存在量化。典范环境由 `envOver`{.Agda} 满足子句，`envOverAt-transport`{.Agda} 沿三条等式把这个满足关系移到 `z ∷ γ`{.Agda}，与 `outof`{.Agda} 的证明完全一样。
<!--ja-->
**証明** 順方向の含意については、`z`{.Agda} を `Ei`{.Agda} の集合に属するとする。等式 `qE`{.Agda} により `z`{.Agda} は `envSet B m`{.Agda} に属し、`envSet-out`{.Agda} が層化存在量化の下で、正準グラフが `z`{.Agda} である環境 `g`{.Agda} を与える。目標は充足、すなわち真理値なので、`recΩ`{.Agda} が存在量化を開ける。正準環境は `envOver`{.Agda} により節を充足し、`envOverAt-transport`{.Agda} がその充足を `outof`{.Agda} の証明とまったく同じように三つの等式に沿って `z ∷ γ`{.Agda} へ移す。
<!--/-->

```agda
    fwd z hz = recΩ ((z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi))
      (λ { (g , eg) → envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
             (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
             (sym eg) (sym qd) (sym qb) (envOver B g) })
      (envSet-out B m z (subst (λ w → z .fst ∈ᵗ w) qE hz))
```

<!--en-->
The backward implication is the converse: every set that satisfies the clause over the extended environment is a member of the set at `Ei`{.Agda}.
<!--zh-->
反向蕴涵是它的逆：每个在扩张后的环境上满足子句的集合，都是 `Ei`{.Agda} 处集合的成员。
<!--ja-->
逆向きの含意はその逆である。拡張された環境の上で節を充足する各集合は、`Ei`{.Agda} の集合の要素である。
<!--/-->

```agda
    bwd : (z : S) → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
        → z .fst ∈ᵗ (lookup Ei γ) .fst
```

<!--en-->
For the backward implication, given the satisfaction `h`{.Agda} of the clause at `z ∷ γ`{.Agda}, the recovery module produces an environment `Recover.g`{.Agda} whose canonical graph is `z`{.Agda}, by `Recover.recovers`{.Agda}. By `envSet-in`{.Agda} the canonical graph belongs to `envSet B m`{.Agda}, so `z`{.Agda} does, and the equation `qE`{.Agda} carries this membership to the set at `Ei`{.Agda}.
<!--zh-->
对于反向蕴涵，给定子句在 `z ∷ γ`{.Agda} 处的满足关系 `h`{.Agda}，恢复模块由 `Recover.recovers`{.Agda} 产生环境 `Recover.g`{.Agda}，其典范图是 `z`{.Agda}。由 `envSet-in`{.Agda}，该典范图属于 `envSet B m`{.Agda}，所以 `z`{.Agda} 也属于它，再由等式 `qE`{.Agda} 把这个成员关系搬到 `Ei`{.Agda} 处的集合。
<!--ja-->
逆向きの含意については、節の `z ∷ γ`{.Agda} での充足 `h`{.Agda} が与えられたとき、復元のモジュールは `Recover.recovers`{.Agda} により、正準グラフが `z`{.Agda} である環境 `Recover.g`{.Agda} を作る。`envSet-in`{.Agda} によりその正準グラフは `envSet B m`{.Agda} に属するので `z`{.Agda} も属し、等式 `qE`{.Agda} がこの帰属を `Ei`{.Agda} の集合へ運ぶ。
<!--/-->

```agda
    bwd z h = subst (λ w → z .fst ∈ᵗ w) (sym qE)
      (subst (λ w → w ∈ᵗ (envSet B m) .fst)
        (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb h))
        (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb h)))
```

</div>
</details>

