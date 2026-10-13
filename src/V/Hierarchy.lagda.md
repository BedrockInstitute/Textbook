```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The cumulative hierarchy
<!--zh-->
# 累积层级
<!--ja-->
# 累積階層
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
This chapter defines the [cumulative hierarchy]{.term-intro #cumulative-hierarchy} as the higher inductive type `V♯`{.Agda}, which is closed under gluing along irrefutable propositions and is therefore a sheaf, with a membership relation `_∈_`{.Agda} valued in null propositions. It equips the [hierarchy]{.term-intro #hierarchy} with the structure `𝒮ᵥ`{.Agda} and proves extensionality, the well-foundedness of membership (`foundationV`{.Agda}), and recursion and induction along membership. With no assumption, the hierarchy is locally small: the [bisimulation]{.term-intro #bisimulation} `_~_`{.Agda} gives every equality and every membership a small truth value (`locallySmall`{.Agda}, `∈-small`{.Agda}). Every set is merely presented as a `sett`{.Agda} (`presented`{.Agda}), and a set can be separated by any condition valued in the small truth values (`separate₀`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章把[累积层级]{.term-intro #cumulative-hierarchy}定义为高阶归纳类型 `V♯`{.Agda}。它在沿不可反驳命题的粘合下封闭，因而是一个[层]{.term-ref #sheaf}，其成员关系 `_∈_`{.Agda} 取值于零化命题。本章为[层级]{.term-intro #hierarchy}配备结构 `𝒮ᵥ`{.Agda}，并证明外延性、成员关系的良基性 `foundationV`{.Agda}，以及沿成员关系的递归与归纳。无需任何假设，[层级]{.term-ref #hierarchy}是局部小的：[互模拟]{.term-intro #bisimulation} `_~_`{.Agda} 为每个等式与每个成员关系提供小真值 (`locallySmall`{.Agda}、`∈-small`{.Agda})。每个集合都单纯地呈现为一个 `sett`{.Agda} (`presented`{.Agda})，并且集合可以按任何取值于小真值的条件分离 (`separate₀`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は[累積階層]{.term-intro #cumulative-hierarchy}を高階帰納型 `V♯`{.Agda} として定義する。この型は反論不能な命題に沿った貼り合わせで閉じており、したがって層であり、帰属関係 `_∈_`{.Agda} は零化命題に値をとる。[階層]{.term-intro #hierarchy}に構造 `𝒮ᵥ`{.Agda} を備え、外延性、帰属関係の整礎性 `foundationV`{.Agda}、帰属関係に沿った再帰と帰納を示す。仮定なしに階層は局所的に小さい。[双模倣]{.term-intro #bisimulation} `_~_`{.Agda} がすべての等式とすべての帰属関係に小さな真理値を与える (`locallySmall`{.Agda}、`∈-small`{.Agda})。すべての集合は単に `sett`{.Agda} として提示され (`presented`{.Agda})、集合は小さな真理値に値をとる任意の条件で分出できる (`separate₀`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Hierarchy {ℓ : Level} where
```

```agda
open import Base.InternalClassical using ( hasSize; isPropHasSize )
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; nullΠ; null∧; null¬; hProp♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯
        ; glueHProp♯; glueHProp♯-β; sepHProp♯; Ω♯; Ω♯≡
        ; ∥_∥♯[_]; ∣_∣♯; ∥_∥♯ₚ[_]; squash♯; irrefutable♯; null∥∥♯; rec♯; recΩ; bind♯; map♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
```

<!--en-->
## Sets as a higher inductive type

The iterative conception builds a set from sets: given a family of sets indexed by a type, collect its values. In type theory this is a [higher inductive type]{.term-ref #higher-inductive-type}. One constructor forms the set of the values of a family, and path constructors must say when two [presentations]{.term-intro #presentation} give the same set, namely when they have the same members. Two choices distinguish the type below from the textbook one. First, the book has no excluded middle, and an ordinary truncated existence is not null in general, so "some index has this value" is expressed by the sheaf existential, which stays among the null propositions. Second, further constructors close the type under gluing along irrefutable propositions, which makes it a sheaf.
<!--zh-->
## 作为高阶归纳类型的集合

迭代的集合观由集合构造集合：给定一族由某个类型索引的集合，就把它的取值收集起来。在类型论中，这是一个[高阶归纳类型]{.term-ref #higher-inductive-type}。一个构造子形成一族集合的取值所成的集合，而路径构造子必须说明两个[呈现]{.term-intro #presentation}何时给出同一个集合，也就是何时它们有相同的元素。下面的类型与教科书中的类型有两处不同。第一，本书没有排中律，而普通的截断存在量化一般不是零化的，所以「某个指标取这个值」由层化存在量化表达，它仍然留在零化命题之中。第二，另有构造子使该类型沿不可反驳命题的粘合封闭，这使它成为一个[层]{.term-ref #sheaf}。
<!--ja-->
## 高階帰納型としての集合

反復的な集合観は、集合から集合を作る。型で添字づけられた集合の族が与えられたとき、その値を集めるのである。型理論では、これは[高階帰納型]{.term-ref #higher-inductive-type}である。一つの構成子が族の値からなる集合を作り、経路の構成子は、二つの[提示]{.term-intro #presentation}がいつ同じ集合を与えるか、すなわち同じ要素をもつときを述べなければならない。下の型は教科書の型と二点で異なる。第一に、本書には排中律がなく、通常の切り詰められた存在は一般に零化的でないので、「ある添字がこの値をもつ」は層化存在量化で表され、零化命題の内にとどまる。第二に、さらなる構成子が型を反論不能な命題に沿った貼り合わせについて閉じさせ、これが型を層にする。
<!--/-->

<!--en-->
Four facts from the Cubical library serve the chapter. The fibre of a function states that an element is a value of a family. An equivalence between two propositions follows from implications in both directions, and an equivalence acts on the codomain of a dependent function type. A family of propositions has a dependent path over every path of its base and a dependent square over every square, which is how the eliminators below treat the path constructors. A dependent function with three arguments into propositions is again a proposition.
<!--zh-->
Cubical 库的四个事实服务于本章。函数的纤维表达「某元素是某一族的取值」。两个方向的蕴涵给出两个命题之间的等价，而等价作用于依值函数类型的值域。命题族在其底空间的每条路径上都有依值路径，在每个方块上都有依值方块，下面的消去子正是这样处理路径构造子的。三个参数、取值于命题的依值函数仍是命题。
<!--ja-->
Cubical ライブラリの四つの事実が本章に使われる。関数のファイバーは、元が族の値であることを表す。二つの命題の間の同値は両向きの含意から得られ、同値は依存関数型の値域に作用する。命題の族は、底空間のどの経路の上にも依存経路を、どの正方形の上にも依存正方形をもち、以下の除去子は経路の構成子をこのように扱う。命題に値をとる三引数の依存関数は、再び命題である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv; equivΠCod )
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
```

<!--en-->
**Definition** (`V♯`{.Agda}) The type `V♯`{.Agda} lives in `Type (ℓ-suc ℓ)`{.Agda}, one level above its index types. The constructor `sett`{.Agda} forms the set of the values of a family `ix`{.Agda}, indexed by a type `X`{.Agda} at level `ℓ`{.Agda}.
<!--zh-->
**定义** (`V♯`{.Agda}) 类型 `V♯`{.Agda} 位于 `Type (ℓ-suc ℓ)`{.Agda}，比它的指标类型高一级。构造子 `sett`{.Agda} 形成由等级 `ℓ`{.Agda} 的类型 `X`{.Agda} 索引的族 `ix`{.Agda} 的取值所成的集合。
<!--ja-->
**定義** (`V♯`{.Agda}) 型 `V♯`{.Agda} は `Type (ℓ-suc ℓ)`{.Agda} にあり、添字の型より一つ上のレベルである。構成子 `sett`{.Agda} は、レベル `ℓ`{.Agda} の型 `X`{.Agda} で添字づけられた族 `ix`{.Agda} の値からなる集合を作る。
<!--/-->

```agda
data V♯ : Type (ℓ-suc ℓ) where
  sett   : (X : Type ℓ) → (X → V♯) → V♯
```

<!--en-->
The path constructor `seteq`{.Agda} identifies two presentations `sett X ix`{.Agda} and `sett Y iy`{.Agda} that have the same members. Each `ix a`{.Agda} is, in the sense of the sheaf existential `∥_∥♯[_]`{.Agda}, a value of `iy`{.Agda}, and conversely. The fibre `fiber iy (ix a)`{.Agda} collects the indices `b`{.Agda} with `iy b ≡ ix a`{.Agda}.
<!--zh-->
路径构造子 `seteq`{.Agda} 把有相同元素的两个呈现 `sett X ix`{.Agda} 与 `sett Y iy`{.Agda} 等同起来。每个 `ix a`{.Agda} 在层化存在量化 `∥_∥♯[_]`{.Agda} 的意义下是 `iy`{.Agda} 的取值，反之亦然。纤维 `fiber iy (ix a)`{.Agda} 收集满足 `iy b ≡ ix a`{.Agda} 的指标 `b`{.Agda}。
<!--ja-->
経路の構成子 `seteq`{.Agda} は、同じ要素をもつ二つの提示 `sett X ix`{.Agda} と `sett Y iy`{.Agda} を同一視する。各 `ix a`{.Agda} は、層化存在量化 `∥_∥♯[_]`{.Agda} の意味で `iy`{.Agda} の値であり、逆も成り立つ。ファイバー `fiber iy (ix a)`{.Agda} は `iy b ≡ ix a`{.Agda} を満たす添字 `b`{.Agda} を集める。
<!--/-->

```agda
  seteq  : (X Y : Type ℓ) (ix : X → V♯) (iy : Y → V♯)
         → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ])
         → ((b : Y) → ∥ fiber ix (iy b) ∥♯[ ℓ ])
         → sett X ix ≡ sett Y iy
```

<!--en-->
Two constructors close the type under gluing. A family `h`{.Agda} of sets over an irrefutable proposition `P`{.Agda} has a glued set `glue P d h`{.Agda}, where `d`{.Agda} proves that `P`{.Agda} is irrefutable. The path constructor `glue-β`{.Agda} says that the glued set equals `h p`{.Agda} under each proof `p`{.Agda} of `P`{.Agda}.
<!--zh-->
两个构造子使类型在粘合下封闭。不可反驳命题 `P`{.Agda} 之上的一族集合 `h`{.Agda} 有粘合集合 `glue P d h`{.Agda}，其中 `d`{.Agda} 证明 `P`{.Agda} 不可反驳。路径构造子 `glue-β`{.Agda} 说，在 `P`{.Agda} 的每个证明 `p`{.Agda} 之下，粘合集合等于 `h p`{.Agda}。
<!--ja-->
二つの構成子が型を貼り合わせについて閉じさせる。反論不能な命題 `P`{.Agda} 上の集合の族 `h`{.Agda} には、貼り合わせた集合 `glue P d h`{.Agda} がある。ここで `d`{.Agda} は `P`{.Agda} が反論不能であることの証明である。経路の構成子 `glue-β`{.Agda} は、`P`{.Agda} の各証明 `p`{.Agda} のもとで貼り合わせた集合が `h p`{.Agda} に等しいことを述べる。
<!--/-->

```agda
  glue   : (P : hProp ℓ) → isIrrefutable P → (⟨ P ⟩ → V♯) → V♯
  glue-β : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯) (p : ⟨ P ⟩) → glue P d h ≡ h p
```

<!--en-->
Separation says that equality can be checked under an irrefutable hypothesis: two sets that are equal under every proof of an irrefutable proposition are equal. Finally `trunc`{.Agda} makes the type a set, so that equality of sets is a proposition. Gluing and separation together will make `V♯`{.Agda} a sheaf.
<!--zh-->
分离说明相等可以在不可反驳的假设之下检验：在不可反驳命题的每个证明之下相等的两个集合是相等的。最后 `trunc`{.Agda} 使该类型成为集合，于是集合之间的相等是命题。粘合与分离合起来使 `V♯`{.Agda} 成为[层]{.term-ref #sheaf}。
<!--ja-->
分離は、等しさが反論不能な仮定のもとで検査できることを述べる。反論不能な命題の各証明のもとで等しい二つの集合は等しい。最後に `trunc`{.Agda} が型を集合にするので、集合の間の等しさは命題になる。貼り合わせと分離を合わせると、`V♯`{.Agda} は層になる。
<!--/-->

```agda
  sep    : (P : hProp ℓ) → isIrrefutable P → (x y : V♯) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet V♯
```

<!--en-->
## Membership

Membership is defined by recursion on the second argument. Its values are null propositions in `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, so each path constructor of `V♯`{.Agda} must be sent to an equality between null propositions. By `hProp♯≡`{.Agda}, two null propositions are equal as soon as each implies the other. For `seteq`{.Agda} these implications come from the mutual inclusion of the two presentations.
<!--zh-->
## 成员关系

成员关系对第二个参数递归地定义。它的取值是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中的零化命题，所以 `V♯`{.Agda} 的每个路径构造子都必须被送到零化命题之间的等式。由 `hProp♯≡`{.Agda}，两个零化命题只要互相蕴涵就相等。对 `seteq`{.Agda}，这些蕴涵来自两个呈现的相互包含。
<!--ja-->
## 帰属関係

帰属関係は第二引数に関する再帰で定義される。その値は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題なので、`V♯`{.Agda} の各経路の構成子は零化命題の間の等式へ送られなければならない。`hProp♯≡`{.Agda} により、二つの零化命題は互いに含意すれば等しい。`seteq`{.Agda} では、これらの含意は二つの提示の相互包含から得られる。
<!--/-->

<!--en-->
**Lemma** (`transfer`{.Agda}) If every `ix a`{.Agda} is, in the sense of the sheaf existential, a value of `iy`{.Agda}, then every `A`{.Agda} that is a value of `ix`{.Agda} is too. The sheaf existential continues under `bind♯`{.Agda}: from `iy b ≡ ix a`{.Agda} and `ix a ≡ A`{.Agda} we obtain `iy b ≡ A`{.Agda}.
<!--zh-->
**引理** (`transfer`{.Agda}) 若每个 `ix a`{.Agda} 在层化存在量化的意义下是 `iy`{.Agda} 的取值，则 `ix`{.Agda} 的每个取值 `A`{.Agda} 也是。层化存在量化在 `bind♯`{.Agda} 之下继续：由 `iy b ≡ ix a`{.Agda} 与 `ix a ≡ A`{.Agda} 得到 `iy b ≡ A`{.Agda}。
<!--ja-->
**補題** (`transfer`{.Agda}) どの `ix a`{.Agda} も層化存在量化の意味で `iy`{.Agda} の値なら、`ix`{.Agda} の値である任意の `A`{.Agda} もそうである。層化存在量化は `bind♯`{.Agda} の下で続けられ、`iy b ≡ ix a`{.Agda} と `ix a ≡ A`{.Agda} から `iy b ≡ A`{.Agda} が得られる。
<!--/-->

```agda
private
  transfer : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯} {A : V♯}
           → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ]) → ∥ fiber ix A ∥♯[ ℓ ] → ∥ fiber iy A ∥♯[ ℓ ]
  transfer f t = bind♯ t λ u → bind♯ (f (u .fst)) λ v → ∣ v .fst , v .snd ∙ u .snd ∣♯
```

<!--en-->
**Definition** (`_∈_`{.Agda}) The membership `A ∈ x`{.Agda} is a null proposition, defined by recursion on `x`{.Agda}.
<!--zh-->
**定义** (`_∈_`{.Agda}) 成员关系 `A ∈ x`{.Agda} 是零化命题，对 `x`{.Agda} 递归地定义。
<!--ja-->
**定義** (`_∈_`{.Agda}) 帰属 `A ∈ x`{.Agda} は零化命題であり、`x`{.Agda} に関する再帰で定義される。
<!--/-->

```agda
infix 5 _∈_
_∈_ : V♯ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
```

<!--en-->
For a presented set, `A`{.Agda} is a member when it is, in the sense of the sheaf existential, a value of the family. This proposition is null by `null∥∥♯`{.Agda}.
<!--zh-->
对呈现的集合，`A`{.Agda} 是它的元素，当且仅当它在层化存在量化的意义下是该族的取值。这个命题由 `null∥∥♯`{.Agda} 是零化的。
<!--ja-->
提示された集合では、`A`{.Agda} が要素であるとは、層化存在量化の意味でそれが族の値であることである。この命題は `null∥∥♯`{.Agda} により零化的である。
<!--/-->

```agda
A ∈ sett X ix = ∥ fiber ix A ∥♯ₚ[ ℓ ] , null∥∥♯ (fiber ix A)
```

<!--en-->
On the path constructor `seteq`{.Agda}, the two memberships are equal because each implies the other by `transfer`{.Agda}; the variable `i`{.Agda} is the path parameter.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，两个成员关系相等，因为由 `transfer`{.Agda} 它们互相蕴涵；变量 `i`{.Agda} 是路径参数。
<!--ja-->
経路の構成子 `seteq`{.Agda} の上では、`transfer`{.Agda} によって二つの帰属が互いに含意するので、それらは等しい。変数 `i`{.Agda} は経路のパラメータである。
<!--/-->

```agda
A ∈ seteq X Y ix iy f g i =
  hProp♯≡ {A = A ∈ sett X ix} {B = A ∈ sett Y iy} (transfer f) (transfer g) i
```

<!--en-->
For a glued set, membership is the universal quantification, over the proofs of the irrefutable proposition, of membership in the parts. The gluing of null propositions `glueHProp♯`{.Agda} provides it, and `glueHProp♯-β`{.Agda} handles the path constructor `glue-β`{.Agda}.
<!--zh-->
对粘合集合，成员关系是对不可反驳命题的各个证明所取的、属于各部分的全称量化。零化命题的粘合 `glueHProp♯`{.Agda} 提供它，而 `glueHProp♯-β`{.Agda} 处理路径构造子 `glue-β`{.Agda}。
<!--ja-->
貼り合わせた集合では、帰属は、反論不能な命題の各証明にわたる、各部分への帰属の全称量化である。零化命題の貼り合わせ `glueHProp♯`{.Agda} がそれを与え、`glueHProp♯-β`{.Agda} が経路の構成子 `glue-β`{.Agda} を扱う。
<!--/-->

```agda
A ∈ glue P d h = glueHProp♯ P d (λ p → A ∈ h p)
A ∈ glue-β P d h p i = glueHProp♯-β P d (λ p → A ∈ h p) p i
```

<!--en-->
The remaining constructors use the other structure of null propositions: `sepHProp♯`{.Agda} for `sep`{.Agda}, and, because `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} is a set (`isSetHProp♯`{.Agda}), the two-dimensional path for `trunc`{.Agda}.
<!--zh-->
其余构造子用到零化命题的其他结构：`sep`{.Agda} 用 `sepHProp♯`{.Agda}；因为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 是集合 (`isSetHProp♯`{.Agda})，`trunc`{.Agda} 的二维路径也由它给出。
<!--ja-->
残りの構成子は零化命題の他の構造を使う。`sep`{.Agda} には `sepHProp♯`{.Agda} を使い、`hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} が集合である (`isSetHProp♯`{.Agda}) ことから、`trunc`{.Agda} の二次元の経路が得られる。
<!--/-->

```agda
A ∈ sep P d x y k i = sepHProp♯ P d (A ∈ x) (A ∈ y) (λ p j → A ∈ k p j) i
A ∈ trunc x y p q i j =
  isSetHProp♯ ℓ (ℓ-suc ℓ) (A ∈ x) (A ∈ y) (λ k → A ∈ p k) (λ k → A ∈ q k) i j
```

<!--en-->
## Equality and the structure of sets

Equality of sets is a proposition, because `V♯`{.Agda} is a set. It is moreover null: a path between sets can be proved under an irrefutable hypothesis. This is what allows the proofs below, which build paths in `V♯`{.Agda}, to use sheaf existentials.
<!--zh-->
## 相等与集合的结构

集合之间的相等是命题，因为 `V♯`{.Agda} 是集合。它还是零化的：集合之间的路径可以在不可反驳的假设之下证明。这使得下面构造 `V♯`{.Agda} 中路径的证明可以使用层化存在量化。
<!--ja-->
## 等しさと集合の構造

集合の間の等しさは、`V♯`{.Agda} が集合であるから命題である。さらにそれは零化的であり、集合の間の経路は反論不能な仮定のもとで証明できる。これにより、以下の `V♯`{.Agda} の中で経路を作る証明が、層化存在量化を使える。
<!--/-->

<!--en-->
**Construction** (`Path♯`{.Agda}) The path type `x ≡ y`{.Agda}, regarded as a proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**构造** (`Path♯`{.Agda}) 路径类型 `x ≡ y`{.Agda}，视作等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
**構成** (`Path♯`{.Agda}) 経路の型 `x ≡ y`{.Agda} を、レベル `ℓ-suc ℓ`{.Agda} の命題と見なしたもの。
<!--/-->

```agda
Path♯ : V♯ → V♯ → hProp (ℓ-suc ℓ)
Path♯ x y = (x ≡ y) , trunc x y
```

<!--en-->
**Lemma** (`nullPath`{.Agda}) This proposition is null. Given an irrefutable `P`{.Agda} and a path from `x`{.Agda} to `y`{.Agda} under each proof of `P`{.Agda}, the separation constructor `sep`{.Agda} provides the path.
<!--zh-->
**引理** (`nullPath`{.Agda}) 这个命题是零化的。给定不可反驳的 `P`{.Agda}，以及在 `P`{.Agda} 的每个证明之下从 `x`{.Agda} 到 `y`{.Agda} 的路径，分离构造子 `sep`{.Agda} 提供所需的路径。
<!--ja-->
**補題** (`nullPath`{.Agda}) この命題は零化的である。反論不能な `P`{.Agda} と、`P`{.Agda} の各証明のもとでの `x`{.Agda} から `y`{.Agda} への経路が与えられると、分離の構成子 `sep`{.Agda} が経路を与える。
<!--/-->

```agda
nullPath : (x y : V♯) → isNull ℓ (Path♯ x y)
nullPath x y P d f = sep P d x y f
```

<!--en-->
**Construction** (`PathΩ`{.Agda}) Equality as a truth value of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
**构造** (`PathΩ`{.Agda}) 作为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的真值的相等。
<!--ja-->
**構成** (`PathΩ`{.Agda}) `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値としての等しさ。
<!--/-->

```agda
PathΩ : V♯ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
PathΩ x y = Path♯ x y , nullPath x y
```

<!--en-->
**Lemma** (`recPath`{.Agda}) A path between `u`{.Agda} and `v`{.Agda} can be obtained from a sheaf existential, as soon as one is obtained from each witness. This is `recΩ`{.Agda} at the truth value `PathΩ u v`{.Agda}.
<!--zh-->
**引理** (`recPath`{.Agda}) 只要从每个见证都能得到 `u`{.Agda} 与 `v`{.Agda} 之间的一条路径，就可以从层化存在量化得到这样一条路径。这就是在真值 `PathΩ u v`{.Agda} 上的 `recΩ`{.Agda}。
<!--ja-->
**補題** (`recPath`{.Agda}) 各証人から `u`{.Agda} と `v`{.Agda} の間の経路が得られるなら、層化存在量化からもそのような経路が得られる。これは真理値 `PathΩ u v`{.Agda} での `recΩ`{.Agda} である。
<!--/-->

```agda
recPath : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
recPath u v f t = recΩ (PathΩ u v) f t
```

<!--en-->
**Construction** (`𝒮ᵥ`{.Agda}) The hierarchy is a structure in the sense of `ZFStructure`{.Agda}, with carrier `V♯`{.Agda}.
<!--zh-->
**构造** (`𝒮ᵥ`{.Agda}) 累积层级是 `ZFStructure`{.Agda} 意义下的结构，载体为 `V♯`{.Agda}。
<!--ja-->
**構成** (`𝒮ᵥ`{.Agda}) 累積階層は `ZFStructure`{.Agda} の意味での構造であり、台は `V♯`{.Agda} である。
<!--/-->

```agda
𝒮ᵥ : ZFStructure (ℓ-suc ℓ) (hProp♯ ℓ (ℓ-suc ℓ))
```

<!--en-->
The carrier is a set by `trunc`{.Agda}. The equality is path equality, which is a null proposition by `nullPath`{.Agda}, and the membership is `_∈_`{.Agda}.
<!--zh-->
载体由 `trunc`{.Agda} 是集合。等词是路径相等，由 `nullPath`{.Agda} 它是零化命题；成员关系是 `_∈_`{.Agda}。
<!--ja-->
台は `trunc`{.Agda} により集合である。等号は経路による等しさで、`nullPath`{.Agda} により零化命題であり、帰属関係は `_∈_`{.Agda} である。
<!--/-->

```agda
𝒮ᵥ = record
  { S      = V♯
  ; isSetS = trunc
  ; _≈ˢ_   = λ x y → ((x ≡ y) , trunc x y) , λ P d f → sep P d x y f
  ; _∈ˢ_   = _∈_ }
```

<!--en-->
The underlying type of a membership proof is written `x ∈ᵗ y`{.Agda}. It is the notation of the truth-value view of this structure, and it is the form of membership that the rest of the chapter uses in hypotheses.
<!--zh-->
成员关系证明的底层类型记作 `x ∈ᵗ y`{.Agda}。这是该结构的真值视图的记号，也是本章其余部分在假设中使用的成员关系形式。
<!--ja-->
帰属の証明の基礎型は `x ∈ᵗ y`{.Agda} と書く。これはこの構造の真理値の見方の記法であり、本章の残りが仮定の中で使う帰属の形である。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Eliminating out of the hierarchy

To prove a statement about all sets, or to define a function out of `V♯`{.Agda}, one needs an eliminator with a case for every constructor. The arguments below only ever eliminate into propositions and null propositions, where the path constructors need no attention and gluing is often free.
<!--zh-->
## 从[层级]{.term-ref #hierarchy}出发的消去

要对所有集合证明一个陈述，或定义一个以 `V♯`{.Agda} 为定义域的函数，需要一个对每个构造子都有一种情形的消去子。下面的论证只消去到命题与零化命题之中，在那里路径构造子无需处理，粘合往往是免费的。
<!--ja-->
## 階層からの除去

すべての集合についての主張を証明するには、あるいは `V♯`{.Agda} から関数を定義するには、各構成子に対する場合をもつ除去子が必要である。以下の議論は命題と零化命題への除去だけを行う。そこでは経路の構成子に注意を払う必要がなく、貼り合わせはしばしば無償で得られる。
<!--/-->

<!--en-->
**Theorem** (`elimProp`{.Agda}) A family of propositions over `V♯`{.Agda} holds for every set as soon as two steps are given. The first, `st`{.Agda}, proves the claim for `sett X ix`{.Agda} from the claims for all `ix x`{.Agda}. The second, `gl`{.Agda}, proves it for `glue P d h`{.Agda} from the claims for all `h p`{.Agda}.
<!--zh-->
**定理** (`elimProp`{.Agda}) 只要给出两步，`V♯`{.Agda} 上的命题族就对每个集合成立。第一步 `st`{.Agda} 由对所有 `ix x`{.Agda} 的断言证明对 `sett X ix`{.Agda} 的断言；第二步 `gl`{.Agda} 由对所有 `h p`{.Agda} 的断言证明对 `glue P d h`{.Agda} 的断言。
<!--ja-->
**定理** (`elimProp`{.Agda}) `V♯`{.Agda} 上の命題の族は、二つの段が与えられれば、すべての集合について成り立つ。第一の段 `st`{.Agda} は、すべての `ix x`{.Agda} についての主張から `sett X ix`{.Agda} についての主張を証明する。第二の段 `gl`{.Agda} は、すべての `h p`{.Agda} についての主張から `glue P d h`{.Agda} についての主張を証明する。
<!--/-->

```agda
elimProp : ∀ {ℓz} {Z : V♯ → Type ℓz} → ((s : V♯) → isProp (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix))
         → ((P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
            → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
         → (s : V♯) → Z s
```

<!--en-->
**Proof** Recurse on the constructors. For `sett`{.Agda}, the step `st`{.Agda} is applied to the recursive results at the indexed sets.
<!--zh-->
**证明** 对构造子递归。对 `sett`{.Agda}，把 `st`{.Agda} 作用于各个被索引集合处的递归结果。
<!--ja-->
**証明** 構成子に関して再帰する。`sett`{.Agda} では、添字づけられた集合での再帰の結果に `st`{.Agda} を適用する。
<!--/-->

```agda
elimProp pZ st gl (sett X ix) = st X ix (λ x → elimProp pZ st gl (ix x))
```

<!--en-->
Over the path constructor `seteq`{.Agda} the claim is a dependent path between the two results, which exists because every value of the family is a proposition (`isProp→PathP`{.Agda}).
<!--zh-->
在路径构造子 `seteq`{.Agda} 之上，断言是两个结果之间的依值路径，它存在，因为该族的每个取值都是命题 (`isProp→PathP`{.Agda})。
<!--ja-->
経路の構成子 `seteq`{.Agda} の上では、主張は二つの結果の間の依存経路であり、族のどの値も命題である (`isProp→PathP`{.Agda}) のでそれは存在する。
<!--/-->

```agda
elimProp pZ st gl (seteq X Y ix iy f g i) =
  isProp→PathP (λ i → pZ (seteq X Y ix iy f g i))
    (st X ix (λ x → elimProp pZ st gl (ix x)))
    (st Y iy (λ y → elimProp pZ st gl (iy y))) i
```

<!--en-->
The glued set uses the step `gl`{.Agda}, and the path constructor `glue-β`{.Agda} is again a dependent path between propositions.
<!--zh-->
粘合集合用的是步 `gl`{.Agda}，而路径构造子 `glue-β`{.Agda} 同样是命题之间的依值路径。
<!--ja-->
貼り合わせた集合には段 `gl`{.Agda} を使い、経路の構成子 `glue-β`{.Agda} も命題の間の依存経路である。
<!--/-->

```agda
elimProp pZ st gl (glue P d h) = gl P d h (λ p → elimProp pZ st gl (h p))
elimProp pZ st gl (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (gl P d h (λ p → elimProp pZ st gl (h p))) (elimProp pZ st gl (h p)) i
```

<!--en-->
The separation constructor `sep`{.Agda} gives a dependent path between the results at its two ends.
<!--zh-->
分离构造子 `sep`{.Agda} 给出其两端结果之间的依值路径。
<!--ja-->
分離の構成子 `sep`{.Agda} は、その両端での結果の間の依存経路を与える。
<!--/-->

```agda
elimProp pZ st gl (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (elimProp pZ st gl x) (elimProp pZ st gl y) i
```

<!--en-->
For `trunc`{.Agda} the claim is a dependent square, which exists for the same reason (`isProp→SquareP`{.Agda}).
<!--zh-->
对 `trunc`{.Agda}，断言是依值方块，它因同样的理由而存在 (`isProp→SquareP`{.Agda})。
<!--ja-->
`trunc`{.Agda} では、主張は依存正方形であり、同じ理由で存在する (`isProp→SquareP`{.Agda})。
<!--/-->

```agda
elimProp pZ st gl (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → elimProp pZ st gl x) (λ _ → elimProp pZ st gl y)
    (cong (elimProp pZ st gl) p) (cong (elimProp pZ st gl) q) i j
```

<!--en-->
**Theorem** (`elimNull`{.Agda}) For null propositions only the case of presented sets is needed. The case of glued sets is free, because nullness says exactly that a claim which holds under every proof of an irrefutable proposition holds outright.
<!--zh-->
**定理** (`elimNull`{.Agda}) 对零化命题，只需要呈现集合的情形。粘合集合的情形是免费的，因为零化性恰好说的是：在不可反驳命题的每个证明之下成立的断言就是无条件成立的。
<!--ja-->
**定理** (`elimNull`{.Agda}) 零化命題については、提示された集合の場合だけが必要である。貼り合わせた集合の場合は無償で得られる。零化性とはまさに、反論不能な命題の各証明のもとで成り立つ主張は無条件に成り立つ、ということだからである。
<!--/-->

```agda
elimNull : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((s : V♯) → isNull ℓ (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ Z (ix x) ⟩) → ⟨ Z (sett X ix) ⟩)
         → (s : V♯) → ⟨ Z s ⟩
```

<!--en-->
**Proof** The family is propositional, so `elimProp`{.Agda} applies with the given step for presented sets and with `glueCase`{.Agda} for glued sets.
<!--zh-->
**证明** 该族是命题族，所以 `elimProp`{.Agda} 适用：呈现集合用给定的步，粘合集合用 `glueCase`{.Agda}。
<!--ja-->
**証明** 族は命題的なので `elimProp`{.Agda} が使える。提示された集合には与えられた段を、貼り合わせた集合には `glueCase`{.Agda} を使う。
<!--/-->

```agda
elimNull Z n st = elimProp (λ s → ⟨ Z s ⟩isProp) st glueCase
  where
```

<!--en-->
Given the claims `r p`{.Agda} for the parts `h p`{.Agda}, transport each along `glue-β`{.Agda} to a claim for the glued set. Nullness `n`{.Agda}, applied at the irrefutable proposition `P`{.Agda}, then yields the claim for the glued set outright.
<!--zh-->
给定对各部分 `h p`{.Agda} 的断言 `r p`{.Agda}，把每个断言沿 `glue-β`{.Agda} 传输为对粘合集合的断言。再把零化性 `n`{.Agda} 应用于不可反驳命题 `P`{.Agda}，就直接得到对粘合集合的断言。
<!--ja-->
各部分 `h p`{.Agda} についての主張 `r p`{.Agda} が与えられたとき、それぞれを `glue-β`{.Agda} に沿って貼り合わせた集合についての主張へ輸送する。零化性 `n`{.Agda} を反論不能な命題 `P`{.Agda} に適用すれば、貼り合わせた集合についての主張が無条件に得られる。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → ⟨ Z (h p) ⟩) → ⟨ Z (glue P d h) ⟩
  glueCase P d h r = n (glue P d h) P d λ p → subst (λ s → ⟨ Z s ⟩) (sym (glue-β P d h p)) (r p)
```

<!--en-->
**Lemma** (`isSheafV♯`{.Agda}) The hierarchy is a sheaf. For an irrefutable `P`{.Agda}, the constant map from `V♯`{.Agda} to the functions out of `⟨ P ⟩`{.Agda} has the inverse `glue P d`{.Agda}. The section law is `glue-β`{.Agda}, and the retraction law is `sep`{.Agda}.
<!--zh-->
**引理** (`isSheafV♯`{.Agda}) [层级]{.term-ref #hierarchy}是[层]{.term-ref #sheaf}。对不可反驳的 `P`{.Agda}，从 `V♯`{.Agda} 到 `⟨ P ⟩`{.Agda} 上函数的常值映射有逆 `glue P d`{.Agda}。一条往返律是 `glue-β`{.Agda}，另一条是 `sep`{.Agda}。
<!--ja-->
**補題** (`isSheafV♯`{.Agda}) 階層は層である。反論不能な `P`{.Agda} に対し、`V♯`{.Agda} から `⟨ P ⟩`{.Agda} 上の関数への定値写像は、逆 `glue P d`{.Agda} をもつ。一方の往復則は `glue-β`{.Agda}、他方は `sep`{.Agda} である。
<!--/-->

```agda
isSheafV♯ : isSheaf ℓ V♯
isSheafV♯ P d = isoToEquiv (iso (λ x _ → x) (glue P d)
  (λ h → funExt λ p → glue-β P d h p)
  (λ x → sep P d (glue P d (λ _ → x)) x (glue-β P d (λ _ → x)))) .snd
```

<!--en-->
## Extensionality

Two sets with the same members are equal. Without excluded middle the proof cannot decide whether a given element belongs to a given set, so it proceeds by elimination into null propositions, where only presented sets have to be treated.
<!--zh-->
## 外延性

有相同元素的两个集合相等。没有排中律，证明就不能判定给定元素是否属于给定集合，所以它通过消去到零化命题来进行，在那里只需处理呈现的集合。
<!--ja-->
## 外延性

同じ要素をもつ二つの集合は等しい。排中律がないので、証明は与えられた元が与えられた集合に属するかどうかを判定できない。そこで零化命題への除去によって進め、そこでは提示された集合だけを扱えばよい。
<!--/-->

<!--en-->
**Construction** (`Ext`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, the proposition `Ext x y`{.Agda} says that if the two sets have the same members then they are equal. It is a proposition because its conclusion is one.
<!--zh-->
**构造** (`Ext`{.Agda}) 对集合 `x`{.Agda} 与 `y`{.Agda}，命题 `Ext x y`{.Agda} 说：若两个集合有相同的元素，则它们相等。它是命题，因为它的结论是命题。
<!--ja-->
**構成** (`Ext`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、命題 `Ext x y`{.Agda} は、二つの集合が同じ要素をもつなら等しい、と述べる。結論が命題なので、これは命題である。
<!--/-->

```agda
private
  Ext : V♯ → V♯ → hProp (ℓ-suc ℓ)
  Ext x y = (((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y)
          , isPropΠ2 λ _ _ → trunc x y
```

<!--en-->
**Lemma** (`nullExt`{.Agda}) The proposition `Ext x y`{.Agda} is null. Given its hypotheses `s`{.Agda} and `t`{.Agda} under each proof of an irrefutable proposition, the separation constructor `sep`{.Agda} provides the path.
<!--zh-->
**引理** (`nullExt`{.Agda}) 命题 `Ext x y`{.Agda} 是零化的。给定它的假设 `s`{.Agda} 与 `t`{.Agda}，以及不可反驳命题每个证明之下的路径，分离构造子 `sep`{.Agda} 提供所需的路径。
<!--ja-->
**補題** (`nullExt`{.Agda}) 命題 `Ext x y`{.Agda} は零化的である。その仮定 `s`{.Agda} と `t`{.Agda} のもとで、反論不能な命題の各証明のもとでの経路が与えられると、分離の構成子 `sep`{.Agda} が経路を与える。
<!--/-->

```agda
  nullExt : (x y : V♯) → isNull ℓ (Ext x y)
  nullExt x y P d f s t = sep P d x y λ p → f p s t
```

<!--en-->
**Theorem** (`extensionality`{.Agda}) If every member of `x`{.Agda} is a member of `y`{.Agda} and conversely, then `x ≡ y`{.Agda}.
<!--zh-->
**定理** (`extensionality`{.Agda}) 若 `x`{.Agda} 的每个元素都是 `y`{.Agda} 的元素，反之亦然，则 `x ≡ y`{.Agda}。
<!--ja-->
**定理** (`extensionality`{.Agda}) `x`{.Agda} のすべての要素が `y`{.Agda} の要素であり、逆も成り立つなら、`x ≡ y`{.Agda} である。
<!--/-->

```agda
extensionality : (x y : V♯)
               → ((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y
```

<!--en-->
**Proof** Eliminate on `x`{.Agda} into the null propositions `∀[ y ] Ext x y`{.Agda}, so that only the case of a presented set `sett X ix`{.Agda} remains.
<!--zh-->
**证明** 对 `x`{.Agda} 消去到零化命题 `∀[ y ] Ext x y`{.Agda}，于是只剩呈现集合 `sett X ix`{.Agda} 的情形。
<!--ja-->
**証明** `x`{.Agda} について零化命題 `∀[ y ] Ext x y`{.Agda} へ除去すれば、提示された集合 `sett X ix`{.Agda} の場合だけが残る。
<!--/-->

```agda
extensionality = elimNull (λ x → ∀[ y ∶ V♯ ] Ext x y) (λ x → nullΠ ℓ (Ext x) (nullExt x)) settCase
  where
```

<!--en-->
For `sett X ix`{.Agda}, eliminate on `y`{.Agda} in the same way, so that `y`{.Agda} is `sett Y iy`{.Agda}. The hypotheses `s`{.Agda} and `t`{.Agda}, applied to the members `ix a`{.Agda} and `iy b`{.Agda}, which belong to their sets by `∣ a , refl ∣♯`{.Agda} and `∣ b , refl ∣♯`{.Agda}, are exactly the two inclusions that the constructor `seteq`{.Agda} requires.
<!--zh-->
对 `sett X ix`{.Agda}，同样地对 `y`{.Agda} 消去，于是 `y`{.Agda} 是 `sett Y iy`{.Agda}。把假设 `s`{.Agda} 与 `t`{.Agda} 作用于元素 `ix a`{.Agda} 与 `iy b`{.Agda}，它们分别由 `∣ a , refl ∣♯`{.Agda} 与 `∣ b , refl ∣♯`{.Agda} 属于各自的集合，所得恰是构造子 `seteq`{.Agda} 所需的两个包含。
<!--ja-->
`sett X ix`{.Agda} では、`y`{.Agda} について同じように除去し、`y`{.Agda} を `sett Y iy`{.Agda} とする。仮定 `s`{.Agda} と `t`{.Agda} を要素 `ix a`{.Agda} と `iy b`{.Agda} に適用する。これらは `∣ a , refl ∣♯`{.Agda} と `∣ b , refl ∣♯`{.Agda} によってそれぞれの集合に属し、得られるのはまさに構成子 `seteq`{.Agda} が要求する二つの包含である。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ ∀[ y ∶ V♯ ] Ext (ix x) y ⟩)
           → ⟨ ∀[ y ∶ V♯ ] Ext (sett X ix) y ⟩
  settCase X ix _ = elimNull (Ext (sett X ix)) (nullExt (sett X ix)) λ Y iy _ s t →
    seteq X Y ix iy (λ a → s (ix a) ∣ a , refl ∣♯) (λ b → t (iy b) ∣ b , refl ∣♯)
```

<!--en-->
**Corollary** (`extensionalV`{.Agda}) The same statement with truth values: if `(x ∈ a) ≡ (x ∈ b)`{.Agda} for every `x`{.Agda}, then `a ≡ b`{.Agda}. Transporting along the equality gives the two implications that `extensionality`{.Agda} needs.
<!--zh-->
**推论** (`extensionalV`{.Agda}) 用真值表述的同一陈述：若对每个 `x`{.Agda} 有 `(x ∈ a) ≡ (x ∈ b)`{.Agda}，则 `a ≡ b`{.Agda}。沿这个等式传输，就得到 `extensionality`{.Agda} 所需的两个蕴涵。
<!--ja-->
**系** (`extensionalV`{.Agda}) 真理値で述べた同じ主張。すべての `x`{.Agda} について `(x ∈ a) ≡ (x ∈ b)`{.Agda} なら、`a ≡ b`{.Agda} である。この等式に沿って輸送すれば、`extensionality`{.Agda} が必要とする二つの含意が得られる。
<!--/-->

```agda
extensionalV : {a b : V♯} → ((x : V♯) → (x ∈ a) ≡ (x ∈ b)) → a ≡ b
extensionalV {a} {b} h =
  extensionality a b (λ z → subst ⟨_⟩♯ (h z)) (λ z → subst ⟨_⟩♯ (sym (h z)))
```

<!--en-->
## Well-foundedness of membership

Membership is well-founded in the sheafified sense of accessibility, where accessibility evidence also glues along irrefutable propositions. The module `Sheafified`{.Agda} is applied to the membership of the structure `𝒮ᵥ`{.Agda} at level `ℓ`{.Agda}; we name the instance `W`{.Agda}.
<!--zh-->
## 成员关系的良基性

成员关系在可及性的层化意义下是良基的，其中可及性的证据也沿不可反驳命题粘合。模块 `Sheafified`{.Agda} 被应用到结构 `𝒮ᵥ`{.Agda} 的成员关系与等级 `ℓ`{.Agda} 上；我们把这个实例命名为 `W`{.Agda}。
<!--ja-->
## 帰属関係の整礎性

帰属関係は、到達可能性の層化された意味で整礎であり、到達可能性の証拠も反論不能な命題に沿って貼り合わせられる。モジュール `Sheafified`{.Agda} を構造 `𝒮ᵥ`{.Agda} の帰属関係とレベル `ℓ`{.Agda} に適用し、その実例を `W`{.Agda} と名づける。
<!--/-->

```agda
private module W = Sheafified _∈ᵗ_ ℓ
```

<!--en-->
**Theorem** (`foundationV`{.Agda}) Every set is accessible for membership.
<!--zh-->
**定理** (`foundationV`{.Agda}) 每个集合对成员关系都是可及的。
<!--ja-->
**定理** (`foundationV`{.Agda}) すべての集合は帰属に関して到達可能である。
<!--/-->

```agda
foundationV : W.WellFounded♯
```

<!--en-->
**Proof** Accessibility is a proposition (`W.isPropAcc♯`{.Agda}), so `elimProp`{.Agda} applies, with one case for presented sets and one for glued sets.
<!--zh-->
**证明** 可及性是命题 (`W.isPropAcc♯`{.Agda})，所以 `elimProp`{.Agda} 适用，呈现集合与粘合集合各有一种情形。
<!--ja-->
**証明** 到達可能性は命題 (`W.isPropAcc♯`{.Agda}) なので `elimProp`{.Agda} が使え、提示された集合と貼り合わせた集合に一つずつ場合がある。
<!--/-->

```agda
foundationV = elimProp (λ x → W.isPropAcc♯) settCase glueCase
  where
```

<!--en-->
A set `sett X ix`{.Agda} is accessible when all its members are. A member `y`{.Agda} is, in the sense of the sheaf existential, a value `ix a`{.Agda} of the family. Accessibility of `y`{.Agda} is a null proposition (`W.nullAcc♯`{.Agda}), so `rec♯`{.Agda} lets us assume an actual index and use the induction hypothesis at `ix a`{.Agda}, transported along the path to `y`{.Agda}.
<!--zh-->
集合 `sett X ix`{.Agda} 当它的所有元素都可及时是可及的。一个元素 `y`{.Agda} 在层化存在量化的意义下是该族的某个取值 `ix a`{.Agda}。`y`{.Agda} 的可及性是零化命题 (`W.nullAcc♯`{.Agda})，所以 `rec♯`{.Agda} 允许我们假设有一个实际的指标，并在 `ix a`{.Agda} 处使用归纳假设，再沿通往 `y`{.Agda} 的路径传输。
<!--ja-->
集合 `sett X ix`{.Agda} は、そのすべての要素が到達可能であるとき到達可能である。要素 `y`{.Agda} は、層化存在量化の意味で、族の値 `ix a`{.Agda} である。`y`{.Agda} の到達可能性は零化命題 (`W.nullAcc♯`{.Agda}) なので、`rec♯`{.Agda} により実際の添字を仮定して、`ix a`{.Agda} での帰納法の仮定を `y`{.Agda} への経路に沿って輸送して使える。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯) → ((a : X) → W.Acc♯ (ix a)) → W.Acc♯ (sett X ix)
  settCase X ix ih = W.acc λ y m →
    rec♯ (W.Acc♯ y , W.isPropAcc♯) (W.nullAcc♯ y) (λ u → subst W.Acc♯ (u .snd) (ih (u .fst))) m
```

<!--en-->
For a glued set, a member `y`{.Agda} of `glue P d h`{.Agda} is a member of each `h p`{.Agda}. The induction hypothesis for `h p`{.Agda} then gives accessibility of `y`{.Agda} under each `p`{.Agda}, by `W.access`{.Agda}, and the gluing constructor `W.glue`{.Agda} of accessibility combines them.
<!--zh-->
对粘合集合，`glue P d h`{.Agda} 的元素 `y`{.Agda} 是每个 `h p`{.Agda} 的元素。对 `h p`{.Agda} 的归纳假设经 `W.access`{.Agda} 给出每个 `p`{.Agda} 之下 `y`{.Agda} 的可及性，而可及性的粘合构造子 `W.glue`{.Agda} 把它们合成起来。
<!--ja-->
貼り合わせた集合では、`glue P d h`{.Agda} の要素 `y`{.Agda} は各 `h p`{.Agda} の要素である。`h p`{.Agda} についての帰納法の仮定が `W.access`{.Agda} により各 `p`{.Agda} のもとでの `y`{.Agda} の到達可能性を与え、到達可能性の貼り合わせの構成子 `W.glue`{.Agda} がそれらを組み合わせる。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → W.Acc♯ (h p)) → W.Acc♯ (glue P d h)
  glueCase P d h ih = W.acc λ y m → W.glue P d (λ p → W.access (ih p) y (m p))
```

<!--en-->
Accessibility gives recursion along membership. The module below fixes a family `Y`{.Agda} of sheaves that are sets over `V♯`{.Agda} and a step `step`{.Agda} that computes a value at `x`{.Agda} from the values at its members.
<!--zh-->
可及性给出沿成员关系的递归。下面的模块固定 `V♯`{.Agda} 上一族取值为集合的[层]{.term-ref #sheaf} `Y`{.Agda}，以及一个由元素处的值算出 `x`{.Agda} 处的值的步 `step`{.Agda}。
<!--ja-->
到達可能性は帰属に沿った再帰を与える。次のモジュールは、`V♯`{.Agda} 上の、集合である層の族 `Y`{.Agda} と、要素での値から `x`{.Agda} での値を計算する段 `step`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓy} {Y : V♯ → Type ℓy} (setY : (x : V♯) → isSet (Y x))
         (sY : (x : V♯) → isSheaf ℓ (Y x))
         (step : (x : V♯) → ((y : V♯) → y ∈ᵗ x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The recursor of the accessibility module is instantiated at this family, under the name `R`{.Agda}.
<!--zh-->
可及性模块的递归子在这一族上实例化，名为 `R`{.Agda}。
<!--ja-->
到達可能性のモジュールの再帰子を、この族の上で名前 `R`{.Agda} として実例化する。
<!--/-->

```agda
  private module R = W.Rec setY sY step
```

<!--en-->
**Construction** (`∈-rec`{.Agda}) Applying the recursor to the accessibility proof `foundationV x`{.Agda} defines a value at every set `x`{.Agda}.
<!--zh-->
**构造** (`∈-rec`{.Agda}) 把递归子作用于可及性证明 `foundationV x`{.Agda}，就在每个集合 `x`{.Agda} 处定义一个值。
<!--ja-->
**構成** (`∈-rec`{.Agda}) 再帰子を到達可能性の証明 `foundationV x`{.Agda} に適用すると、すべての集合 `x`{.Agda} での値が定義される。
<!--/-->

```agda
  ∈-rec : (x : V♯) → Y x
  ∈-rec x = R.rec (foundationV x)
```

<!--en-->
**Lemma** (`∈-rec-eq`{.Agda}) The recursion equation: the value at `x`{.Agda} is the step applied to the values at the members of `x`{.Agda}. The law of the recursor is stated for the accessibility proof `foundationV x`{.Agda}, and its recursive calls are made at the proofs `W.access (foundationV x) y r`{.Agda}. These equal `foundationV y`{.Agda}, because accessibility is a proposition (`W.isPropAcc♯`{.Agda}).
<!--zh-->
**引理** (`∈-rec-eq`{.Agda}) 递归方程：`x`{.Agda} 处的值是步作用于 `x`{.Agda} 的各元素处的值。递归子的定律是对可及性证明 `foundationV x`{.Agda} 陈述的，它的递归调用是在证明 `W.access (foundationV x) y r`{.Agda} 处进行的。这些证明等于 `foundationV y`{.Agda}，因为可及性是命题 (`W.isPropAcc♯`{.Agda})。
<!--ja-->
**補題** (`∈-rec-eq`{.Agda}) 再帰の等式。`x`{.Agda} での値は、`x`{.Agda} の要素での値に段を適用したものである。再帰子の法則は到達可能性の証明 `foundationV x`{.Agda} について述べられ、その再帰呼び出しは証明 `W.access (foundationV x) y r`{.Agda} のもとで行われる。到達可能性は命題 (`W.isPropAcc♯`{.Agda}) なので、これらは `foundationV y`{.Agda} に等しい。
<!--/-->

```agda
  ∈-rec-eq : (x : V♯) → ∈-rec x ≡ step x (λ y _ → ∈-rec y)
  ∈-rec-eq x = W.RecLaw.rec-eq setY sY step (foundationV x)
    ∙ cong (step x) (funExt λ y → funExt λ r →
        cong (R.rec {y}) (W.isPropAcc♯ (W.access (foundationV x) y r) (foundationV y)))
```

</div>
</details>

<!--en-->
**Theorem** (`∈-induction`{.Agda}) Induction along membership into null propositions: a null property that holds for a set whenever it holds for all its members holds for every set.
<!--zh-->
**定理** (`∈-induction`{.Agda}) 沿成员关系向零化命题的归纳：若一个零化性质在某集合的所有元素都具有它时对该集合成立，则它对每个集合成立。
<!--ja-->
**定理** (`∈-induction`{.Agda}) 帰属に沿った零化命題への帰納法。ある零化的な性質が、集合のすべての要素がもつときその集合もつなら、すべての集合がもつ。
<!--/-->

```agda
∈-induction : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((x : V♯) → isNull ℓ (Z x))
            → ((x : V♯) → ((y : V♯) → y ∈ᵗ x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : V♯) → ⟨ Z x ⟩
∈-induction = W.induction foundationV
```

<!--en-->
**Corollary** (`∈-irrefl`{.Agda}) No set is a member of itself. The statement is a negation, hence null, so `∈-induction`{.Agda} applies. Given a membership `m : x ∈ᵗ x`{.Agda}, the induction hypothesis at the member `x`{.Agda} of `x`{.Agda}, applied twice to `m`{.Agda}, gives the contradiction.
<!--zh-->
**推论** (`∈-irrefl`{.Agda}) 没有集合属于它自身。该陈述是否定，因而是零化的，所以 `∈-induction`{.Agda} 适用。给定成员关系 `m : x ∈ᵗ x`{.Agda}，在 `x`{.Agda} 的元素 `x`{.Agda} 处的归纳假设连续两次作用于 `m`{.Agda}，便得到矛盾。
<!--ja-->
**系** (`∈-irrefl`{.Agda}) どの集合も自分自身の要素ではない。主張は否定なので零化的であり、`∈-induction`{.Agda} が使える。帰属 `m : x ∈ᵗ x`{.Agda} が与えられたとき、`x`{.Agda} の要素 `x`{.Agda} での帰納法の仮定を `m`{.Agda} に二度適用すれば、矛盾が得られる。
<!--/-->

```agda
∈-irrefl : (A : V♯) → A ∈ᵗ A → ⊥₀
∈-irrefl = ∈-induction Irr (λ x P d f m → d λ p → f p m) λ x ih m → ih x m m
  where
  Irr : V♯ → hProp (ℓ-suc ℓ)
  Irr x = (x ∈ᵗ x → ⊥₀) , isPropΠ λ _ → isProp⊥
```

<!--en-->
**Definition** (`Mem`{.Agda}) The members of a set `v`{.Agda} form a type: the pairs of an element `z`{.Agda} and a proof that `z`{.Agda} belongs to `v`{.Agda}. It lives in `Type (ℓ-suc ℓ)`{.Agda}, like `V♯`{.Agda} itself.
<!--zh-->
**定义** (`Mem`{.Agda}) 集合 `v`{.Agda} 的元素构成一个类型：元素 `z`{.Agda} 与 `z`{.Agda} 属于 `v`{.Agda} 的证明所成的对。它与 `V♯`{.Agda} 一样位于 `Type (ℓ-suc ℓ)`{.Agda}。
<!--ja-->
**定義** (`Mem`{.Agda}) 集合 `v`{.Agda} の要素は型をなす。要素 `z`{.Agda} と、`z`{.Agda} が `v`{.Agda} に属する証明との対である。これは `V♯`{.Agda} と同じく `Type (ℓ-suc ℓ)`{.Agda} にある。
<!--/-->

```agda
Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v
```

<!--en-->
**Fact** (`isProp∈ᵗ`{.Agda}) Membership is a proposition. The type `z ∈ᵗ v`{.Agda} is the underlying type of the null proposition `z ∈ v`{.Agda}, and the second component of its first component certifies that it is a proposition.
<!--zh-->
**事实** (`isProp∈ᵗ`{.Agda}) 成员关系是命题。类型 `z ∈ᵗ v`{.Agda} 是零化命题 `z ∈ v`{.Agda} 的底层类型，其第一分量的第二分量证明它是命题。
<!--ja-->
**事実** (`isProp∈ᵗ`{.Agda}) 帰属は命題である。型 `z ∈ᵗ v`{.Agda} は零化命題 `z ∈ v`{.Agda} の基礎型であり、その第一成分の第二成分がそれが命題であることを証明する。
<!--/-->

```agda
isProp∈ᵗ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ᵗ z v = (z ∈ v) .fst .snd
```

<!--en-->
## Equality is small

Equality of sets, `Path♯ x y`{.Agda}, is a proposition at level `ℓ-suc ℓ`{.Agda}. We show, with no assumption, that it is small: it is equivalent to a proposition at level `ℓ`{.Agda}. The small proposition is a bisimulation `x ~ y`{.Agda}. For presented sets it says that every index of one set has a counterpart in the other, and conversely. A classical definition would quantify existentially over the counterparts. Here the quantifier is the double negation of an existence, which is again a null proposition and stays at level `ℓ`{.Agda}, and `~→≡`{.Agda} turns it back into the sheaf existential that equality requires. The natural home of `~`{.Agda} is therefore the small truth values `Ω♯ ℓ`{.Agda}, the null propositions at level `ℓ`{.Agda} that are tested against irrefutable propositions at the same level.
<!--zh-->
## 相等是小的

集合之间的相等 `Path♯ x y`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的命题。我们在不作任何假设的情况下证明它是小的：它等价于等级 `ℓ`{.Agda} 上的一个命题。这个小命题是一个互模拟 `x ~ y`{.Agda}。对呈现的集合，它说一个集合的每个指标在另一个集合中都有对应者，反之亦然。经典的定义会对对应者作存在量化。这里的量词是存在的双重否定，它仍是零化命题，并且留在等级 `ℓ`{.Agda}，而 `~→≡`{.Agda} 把它重新变回相等所要求的层化存在量化。因此 `~`{.Agda} 的天然归宿是小真值 `Ω♯ ℓ`{.Agda}，即由同一等级的不可反驳命题来检验的、等级 `ℓ`{.Agda} 上的零化命题。
<!--ja-->
## 等しさは小さい

集合の間の等しさ `Path♯ x y`{.Agda} は、レベル `ℓ-suc ℓ`{.Agda} の命題である。これが小さいこと、すなわちレベル `ℓ`{.Agda} の命題と同値であることを、仮定なしに示す。小さな命題は双模倣 `x ~ y`{.Agda} である。提示された集合では、一方の集合のすべての添字が他方に対応者をもち、逆も成り立つ、ということを述べる。古典的な定義なら、対応者について存在量化するだろう。ここでの量化子は存在の二重否定であり、それは再び零化命題でレベル `ℓ`{.Agda} にとどまり、`~→≡`{.Agda} がそれを等しさの要求する層化存在量化へ戻す。したがって `~`{.Agda} の自然な居場所は小さな真理値 `Ω♯ ℓ`{.Agda}、すなわち同じレベルの反論不能な命題で検査されるレベル `ℓ`{.Agda} の零化命題である。
<!--/-->

<!--en-->
### Small truth values

The bisimulation needs a few operations on `Ω♯ ℓ`{.Agda}. They are the operations of the large truth values `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} restricted to level `ℓ`{.Agda}, and they are private to the chapter. We begin with falsity, which is null at every level.
<!--zh-->
### 小真值

互模拟需要 `Ω♯ ℓ`{.Agda} 上的几个运算。它们是大真值 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的运算限制到等级 `ℓ`{.Agda} 的结果，并且是本章私有的。我们从假开始，它在每个等级上都是零化的。
<!--ja-->
### 小さな真理値

双模倣は `Ω♯ ℓ`{.Agda} 上のいくつかの演算を必要とする。それらは大きな真理値 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の演算をレベル `ℓ`{.Agda} に制限したものであり、本章の私的な定義である。まず、どのレベルでも零化的な偽から始める。
<!--/-->

<!--en-->
**Construction** (`⊥ₚ`{.Agda} `null⊥₀`{.Agda}) The empty type as a proposition, and its nullness.

- `⊥ₚ`{.Agda} is the empty type with its proof of being a proposition.
- `null⊥₀`{.Agda} says that it is null: a function from an irrefutable proposition into the empty type refutes the irrefutability.
<!--zh-->
**构造** (`⊥ₚ`{.Agda} `null⊥₀`{.Agda}) 作为命题的空类型，以及它的零化性。

- `⊥ₚ`{.Agda} 是空类型连同它是命题的证明。
- `null⊥₀`{.Agda} 说它是零化的：从不可反驳命题到空类型的函数反驳了不可反驳性。
<!--ja-->
**構成** (`⊥ₚ`{.Agda} `null⊥₀`{.Agda}) 命題としての空型と、その零化性。

- `⊥ₚ`{.Agda} は空型であり、それが命題であることの証明をもつ。
- `null⊥₀`{.Agda} はそれが零化的であることを述べる。反論不能な命題から空型への関数は、その反論不能性を反証する。
<!--/-->

```agda
private
  ⊥ₚ : hProp ℓ-zero
  ⊥ₚ = ⊥₀ , isProp⊥
  null⊥₀ : isNull ℓ ⊥ₚ
  null⊥₀ P d h = d h
```

<!--en-->
**Construction** (`glue₀`{.Agda} `glue₀-β`{.Agda}) Small truth values glue along irrefutable propositions as the large ones do. The irrefutable hypothesis and the values are both taken at level `ℓ`{.Agda}.

- `glue₀`{.Agda} is `glueHProp♯`{.Agda} at these levels.
- `glue₀-β`{.Agda} is `glueHProp♯-β`{.Agda}, the law that the glued value equals each part.
<!--zh-->
**构造** (`glue₀`{.Agda} `glue₀-β`{.Agda}) 小真值像大真值一样沿不可反驳命题粘合。不可反驳的假设与取值都取在等级 `ℓ`{.Agda}。

- `glue₀`{.Agda} 是这些等级上的 `glueHProp♯`{.Agda}。
- `glue₀-β`{.Agda} 是 `glueHProp♯-β`{.Agda}，即粘合所得的值等于每个部分的定律。
<!--ja-->
**構成** (`glue₀`{.Agda} `glue₀-β`{.Agda}) 小さな真理値は、大きな真理値と同じように、反論不能な命題に沿って貼り合わされる。反論不能な仮定も値もレベル `ℓ`{.Agda} で取る。

- `glue₀`{.Agda} はこれらのレベルでの `glueHProp♯`{.Agda} である。
- `glue₀-β`{.Agda} は `glueHProp♯-β`{.Agda}、すなわち貼り合わせた値が各部分に等しいという法則である。
<!--/-->

```agda
  glue₀ : (P : hProp ℓ) → isIrrefutable P → (⟨ P ⟩ → Ω♯ ℓ) → Ω♯ ℓ
  glue₀ = glueHProp♯ {ℓ} {ℓ}
  glue₀-β : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → Ω♯ ℓ) (p : ⟨ P ⟩) → glue₀ P d h ≡ h p
  glue₀-β = glueHProp♯-β {ℓ} {ℓ}
```

<!--en-->
**Construction** (`sep₀`{.Agda}) Two small truth values that are equal under an irrefutable hypothesis are equal. This is `sepHProp♯`{.Agda} at level `ℓ`{.Agda}.
<!--zh-->
**构造** (`sep₀`{.Agda}) 在不可反驳的假设之下相等的两个小真值是相等的。这是等级 `ℓ`{.Agda} 上的 `sepHProp♯`{.Agda}。
<!--ja-->
**構成** (`sep₀`{.Agda}) 反論不能な仮定のもとで等しい二つの小さな真理値は等しい。これはレベル `ℓ`{.Agda} での `sepHProp♯`{.Agda} である。
<!--/-->

```agda
  sep₀ : (P : hProp ℓ) → isIrrefutable P → (A B : Ω♯ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sep₀ = sepHProp♯ {ℓ} {ℓ}
```

<!--en-->
**Construction** (`nn`{.Agda}) The double negation of a type at level `ℓ`{.Agda} is a small truth value, because every negation is null (`null¬`{.Agda}). It is the existence that the bisimulation uses.
<!--zh-->
**构造** (`nn`{.Agda}) 等级 `ℓ`{.Agda} 上类型的双重否定是小真值，因为每个否定都是零化的 (`null¬`{.Agda})。互模拟用的存在就是它。
<!--ja-->
**構成** (`nn`{.Agda}) レベル `ℓ`{.Agda} の型の二重否定は小さな真理値である。どの否定も零化的だからである (`null¬`{.Agda})。双模倣が用いる存在はこれである。
<!--/-->

```agda
  nn : Type ℓ → Ω♯ ℓ
  nn A = ¬ NA , null¬ ℓ NA
    where
    NA : hProp ℓ
    NA = (A → ⊥₀) , isPropΠ λ _ → isProp⊥
```

<!--en-->
**Construction** (`_∧₀_`{.Agda} `∀₀`{.Agda}) Conjunction and universal quantification over a type at level `ℓ`{.Agda} preserve small truth values.

- `_∧₀_`{.Agda} is conjunction, null by `null∧`{.Agda}.
- `∀₀`{.Agda} is universal quantification, null by `nullΠ`{.Agda}.
<!--zh-->
**构造** (`_∧₀_`{.Agda} `∀₀`{.Agda}) 合取以及对等级 `ℓ`{.Agda} 上类型的全称量化保持小真值。

- `_∧₀_`{.Agda} 是合取，由 `null∧`{.Agda} 是零化的。
- `∀₀`{.Agda} 是全称量化，由 `nullΠ`{.Agda} 是零化的。
<!--ja-->
**構成** (`_∧₀_`{.Agda} `∀₀`{.Agda}) 連言と、レベル `ℓ`{.Agda} の型にわたる全称量化は、小さな真理値を保つ。

- `_∧₀_`{.Agda} は連言であり、`null∧`{.Agda} により零化的である。
- `∀₀`{.Agda} は全称量化であり、`nullΠ`{.Agda} により零化的である。
<!--/-->

```agda
  _∧₀_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
  A ∧₀ B = (A .fst ∧ B .fst) , null∧ ℓ (A .fst) (B .fst) (A .snd) (B .snd)
  ∀₀ : {X : Type ℓ} → (X → Ω♯ ℓ) → Ω♯ ℓ
  ∀₀ {X} F = (∀[ x ∶ X ] F x .fst) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)
```

<!--en-->
### Bisimilarity relative to a family

The relation `x ~ y`{.Agda} recurses on both arguments. The module `Inner`{.Agda} is the recursion on the second argument for a fixed first set `sett X ix`{.Agda}. It receives, for each index `x`{.Agda} of `X`{.Agda}, a relation `r x`{.Agda} from `V♯`{.Agda} to the small truth values, which will be `ix x ~_`{.Agda}, already defined by the recursion on the first argument.
<!--zh-->
### 相对于一族的互模拟

关系 `x ~ y`{.Agda} 对两个参数都递归。模块 `Inner`{.Agda} 是在固定第一个集合 `sett X ix`{.Agda} 时对第二个参数的递归。它对 `X`{.Agda} 的每个指标 `x`{.Agda} 接收一个从 `V♯`{.Agda} 到小真值的关系 `r x`{.Agda}，它将是 `ix x ~_`{.Agda}，已经由对第一个参数的递归定义好。
<!--ja-->
### 族に関する双模倣

関係 `x ~ y`{.Agda} は両方の引数について再帰する。モジュール `Inner`{.Agda} は、第一の集合 `sett X ix`{.Agda} を固定したときの第二引数についての再帰である。`X`{.Agda} の各添字 `x`{.Agda} に対し、`V♯`{.Agda} から小さな真理値への関係 `r x`{.Agda} を受け取る。これは `ix x ~_`{.Agda} であり、第一引数についての再帰で既に定義されている。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Inner (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Rel`{.Agda}) For a presentation `iy`{.Agda} indexed by `Y`{.Agda}, `Rel Y iy`{.Agda} says that every index `x`{.Agda} has a counterpart `y`{.Agda} with `r x (iy y)`{.Agda}, and every index `y`{.Agda} has a counterpart `x`{.Agda}. Existence is taken in the double-negation form `nn`{.Agda}, and the two clauses are joined by `_∧₀_`{.Agda}.
<!--zh-->
**构造** (`Rel`{.Agda}) 对由 `Y`{.Agda} 索引的呈现 `iy`{.Agda}，`Rel Y iy`{.Agda} 说：每个指标 `x`{.Agda} 都有对应者 `y`{.Agda} 使 `r x (iy y)`{.Agda}，并且每个指标 `y`{.Agda} 都有对应者 `x`{.Agda}。存在取双重否定的形式 `nn`{.Agda}，两个子句由 `_∧₀_`{.Agda} 连接。
<!--ja-->
**構成** (`Rel`{.Agda}) `Y`{.Agda} で添字づけられた提示 `iy`{.Agda} に対し、`Rel Y iy`{.Agda} は、各添字 `x`{.Agda} が `r x (iy y)`{.Agda} を満たす対応者 `y`{.Agda} をもち、各添字 `y`{.Agda} も対応者 `x`{.Agda} をもつ、と述べる。存在は二重否定の形 `nn`{.Agda} で取り、二つの節は `_∧₀_`{.Agda} で結ばれる。
<!--/-->

```agda
  Rel : (Y : Type ℓ) (iy : Y → V♯) → Ω♯ ℓ
  Rel Y iy = (∀₀ λ x → nn (Σ[ y ∶ Y ] ⟨ r x (iy y) ⟩♯))
           ∧₀ (∀₀ λ y → nn (Σ[ x ∶ X ] ⟨ r x (iy y) ⟩♯))
```

<!--en-->
**Lemma** (`transferRel`{.Agda}) The relation depends only on the set, not on its presentation. If the presentations `iy`{.Agda} and `iy'`{.Agda} have the same members in the sense of the sheaf existential, as `seteq`{.Agda} requires, then `Rel Y iy`{.Agda} implies `Rel Y' iy'`{.Agda}. This is what the path constructor in the definition of `inner`{.Agda} needs.
<!--zh-->
**引理** (`transferRel`{.Agda}) 这个关系只依赖于集合，而不依赖于它的呈现。若呈现 `iy`{.Agda} 与 `iy'`{.Agda} 在层化存在量化的意义下有相同的元素，正如 `seteq`{.Agda} 所要求的，则 `Rel Y iy`{.Agda} 蕴涵 `Rel Y' iy'`{.Agda}。`inner`{.Agda} 的定义中的路径构造子需要的正是这一点。
<!--ja-->
**補題** (`transferRel`{.Agda}) この関係は集合だけに依存し、その提示には依存しない。提示 `iy`{.Agda} と `iy'`{.Agda} が、`seteq`{.Agda} の要求するように、層化存在量化の意味で同じ要素をもつなら、`Rel Y iy`{.Agda} は `Rel Y' iy'`{.Agda} を含意する。`inner`{.Agda} の定義の経路の構成子が必要とするのはこれである。
<!--/-->

```agda
  transferRel : {Y Y' : Type ℓ} {iy : Y → V♯} {iy' : Y' → V♯}
           → ((y : Y) → ∥ fiber iy' (iy y) ∥♯[ ℓ ])
           → ((y' : Y') → ∥ fiber iy (iy' y') ∥♯[ ℓ ])
           → ⟨ Rel Y iy ⟩♯ → ⟨ Rel Y' iy' ⟩♯
```

<!--en-->
**Proof** From the pair `(a , b)`{.Agda} of the two clauses for `Y`{.Agda} we build the two clauses `a'`{.Agda} and `b'`{.Agda} for `Y'`{.Agda}.
<!--zh-->
**证明** 由 `Y`{.Agda} 的两个子句构成的对 `(a , b)`{.Agda}，我们构造 `Y'`{.Agda} 的两个子句 `a'`{.Agda} 与 `b'`{.Agda}。
<!--ja-->
**証明** `Y`{.Agda} の二つの節の対 `(a , b)`{.Agda} から、`Y'`{.Agda} の二つの節 `a'`{.Agda} と `b'`{.Agda} を作る。
<!--/-->

```agda
  transferRel {Y} {Y'} {iy} {iy'} f g (a , b) = a' , b'
    where
```

<!--en-->
Let an index `x`{.Agda} and a refutation `k`{.Agda} of counterparts in `Y'`{.Agda} be given. A counterpart `u`{.Agda} in `Y`{.Agda} would give, through the covering `f`{.Agda}, an index of `Y'`{.Agda} with the same value, merely in the sense of the sheaf existential. Since the empty type is null, `rec♯`{.Agda} lets us use that index, and `k`{.Agda} refutes the original assumption.
<!--zh-->
设给定指标 `x`{.Agda} 以及对 `Y'`{.Agda} 中对应者的反驳 `k`{.Agda}。`Y`{.Agda} 中的对应者 `u`{.Agda} 会经由覆盖 `f`{.Agda} 给出 `Y'`{.Agda} 的一个取值相同的指标，这在层化存在量化的意义下仅仅存在。因为空类型是零化的，`rec♯`{.Agda} 允许我们使用这个指标，于是 `k`{.Agda} 反驳了原来的假设。
<!--ja-->
指標 `x`{.Agda} と、`Y'`{.Agda} の対応者の反証 `k`{.Agda} が与えられたとする。`Y`{.Agda} の対応者 `u`{.Agda} があれば、被覆 `f`{.Agda} を通して、同じ値をもつ `Y'`{.Agda} の添字が層化存在量化の意味で得られる。空型は零化的なので、`rec♯`{.Agda} によりその添字を使え、`k`{.Agda} がもとの仮定を反証する。
<!--/-->

```agda
    a' : (x : X) → ((Σ[ y' ∶ Y' ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    a' x k = a x λ u → rec♯ ⊥ₚ null⊥₀
      (λ v → k (v .fst , subst (λ w → ⟨ r x w ⟩♯) (sym (v .snd)) (u .snd))) (f (u .fst))
```

<!--en-->
The second clause is symmetric. For an index `y'`{.Agda} of `Y'`{.Agda}, the covering `g`{.Agda} gives merely an index `y`{.Agda} of `Y`{.Agda} with the same value, the clause `b`{.Agda} gives a counterpart of `y`{.Agda} up to double negation, and that counterpart is also a counterpart of `y'`{.Agda}.
<!--zh-->
第二个子句是对称的。对 `Y'`{.Agda} 的指标 `y'`{.Agda}，覆盖 `g`{.Agda} 仅仅给出 `Y`{.Agda} 中取值相同的指标 `y`{.Agda}，子句 `b`{.Agda} 在双重否定的意义下给出 `y`{.Agda} 的对应者，而这个对应者也是 `y'`{.Agda} 的对应者。
<!--ja-->
第二の節は対称的である。`Y'`{.Agda} の添字 `y'`{.Agda} に対し、被覆 `g`{.Agda} は同じ値をもつ `Y`{.Agda} の添字 `y`{.Agda} を単に与え、節 `b`{.Agda} は二重否定の意味で `y`{.Agda} の対応者を与え、その対応者は `y'`{.Agda} の対応者でもある。
<!--/-->

```agda
    b' : (y' : Y') → ((Σ[ x ∶ X ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    b' y' k = rec♯ ⊥ₚ null⊥₀
      (λ v → b (v .fst) λ u → k (u .fst , subst (λ w → ⟨ r (u .fst) w ⟩♯) (v .snd) (u .snd))) (g y')
```

<!--en-->
**Definition** (`inner`{.Agda}) The relation of the presented set to a set `y`{.Agda}, defined by recursion on `y`{.Agda}. For a presented set it is `Rel`{.Agda}.
<!--zh-->
**定义** (`inner`{.Agda}) 呈现集合与集合 `y`{.Agda} 的关系，对 `y`{.Agda} 递归地定义。对呈现的集合它就是 `Rel`{.Agda}。
<!--ja-->
**定義** (`inner`{.Agda}) 提示された集合と集合 `y`{.Agda} の関係であり、`y`{.Agda} に関する再帰で定義される。提示された集合では `Rel`{.Agda} である。
<!--/-->

```agda
  inner : V♯ → Ω♯ ℓ
  inner (sett Y iy) = Rel Y iy
```

<!--en-->
On the path constructor `seteq`{.Agda}, the two values are equal as small truth values (`Ω♯≡`{.Agda}) because `transferRel`{.Agda} gives the implication in each direction.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，两个值作为小真值相等 (`Ω♯≡`{.Agda})，因为 `transferRel`{.Agda} 给出每个方向的蕴涵。
<!--ja-->
経路の構成子 `seteq`{.Agda} の上では、`transferRel`{.Agda} が各向きの含意を与えるので、二つの値は小さな真理値として等しい (`Ω♯≡`{.Agda})。
<!--/-->

```agda
  inner (seteq Y Y' iy iy' f g i) =
    Ω♯≡ {A = Rel Y iy} {B = Rel Y' iy'} (transferRel f g) (transferRel g f) i
```

<!--en-->
The remaining constructors are handled by the structure of small truth values: gluing `glue₀`{.Agda} and its law, separation `sep₀`{.Agda}, and, because `Ω♯ ℓ`{.Agda} is a set, `isSetHProp♯`{.Agda} for `trunc`{.Agda}.
<!--zh-->
其余构造子由小真值的结构处理：粘合 `glue₀`{.Agda} 及其定律，分离 `sep₀`{.Agda}，以及因为 `Ω♯ ℓ`{.Agda} 是集合，用 `isSetHProp♯`{.Agda} 处理 `trunc`{.Agda}。
<!--ja-->
残りの構成子は小さな真理値の構造で扱われる。貼り合わせ `glue₀`{.Agda} とその法則、分離 `sep₀`{.Agda}、そして `Ω♯ ℓ`{.Agda} が集合であることから `trunc`{.Agda} には `isSetHProp♯`{.Agda} を使う。
<!--/-->

```agda
  inner (glue P d h) = glue₀ P d (λ p → inner (h p))
  inner (glue-β P d h p i) = glue₀-β P d (λ p → inner (h p)) p i
  inner (sep P d x y k i) = sep₀ P d (inner x) (inner y) (λ p j → inner (k p j)) i
  inner (trunc x y p q i j) =
    isSetHProp♯ ℓ ℓ (inner x) (inner y) (λ k → inner (p k)) (λ k → inner (q k)) i j
```

</div>
</details>

<!--en-->
The first set of the bisimulation may also change its presentation, and then the family `r`{.Agda} changes with it. If two families cover each other in the sense of the sheaf existential, the relations they define are equal. The module below fixes the two families `r`{.Agda} and `r'`{.Agda} together with the covering hypotheses `H`{.Agda} and `H'`{.Agda}.
<!--zh-->
互模拟的第一个集合也可以改变它的呈现，这时族 `r`{.Agda} 随之改变。若两族在层化存在量化的意义下相互覆盖，则它们定义的关系相等。下面的模块固定两族 `r`{.Agda} 与 `r'`{.Agda}，以及覆盖假设 `H`{.Agda} 与 `H'`{.Agda}。
<!--ja-->
双模倣の第一の集合もその提示を変えうるので、そのとき族 `r`{.Agda} も変わる。二つの族が層化存在量化の意味で互いに被覆しあうなら、それらが定める関係は等しい。次のモジュールは二つの族 `r`{.Agda} と `r'`{.Agda}、および被覆の仮定 `H`{.Agda} と `H'`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module InnerExt (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω♯ ℓ) (H : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ]) (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`fwd`{.Agda}) For a presentation `iy`{.Agda}, the clauses for the family `r`{.Agda} imply the clauses for `r'`{.Agda}. An index `x'`{.Agda} of the second family is covered by `H'`{.Agda} by an index `x`{.Agda} of the first with the same relation, and the counterpart that the first clause finds for `x`{.Agda} serves for `x'`{.Agda}.
<!--zh-->
**引理** (`fwd`{.Agda}) 对呈现 `iy`{.Agda}，族 `r`{.Agda} 的子句蕴涵族 `r'`{.Agda} 的子句。第二族的指标 `x'`{.Agda} 由 `H'`{.Agda} 被第一族的一个指标 `x`{.Agda} 覆盖，它们的关系相同，而第一个子句为 `x`{.Agda} 找到的对应者也适用于 `x'`{.Agda}。
<!--ja-->
**補題** (`fwd`{.Agda}) 提示 `iy`{.Agda} に対し、族 `r`{.Agda} の節は族 `r'`{.Agda} の節を含意する。第二の族の添字 `x'`{.Agda} は、`H'`{.Agda} により、同じ関係をもつ第一の族の添字 `x`{.Agda} に被覆され、第一の節が `x`{.Agda} に見つける対応者が `x'`{.Agda} にも使える。
<!--/-->

```agda
  fwd : (Y : Type ℓ) (iy : Y → V♯) → ⟨ Inner.Rel X r Y iy ⟩♯ → ⟨ Inner.Rel X' r' Y iy ⟩♯
  fwd Y iy (a , b) = a' , b'
    where
```

<!--en-->
The first clause is as just described, with the covering used under `rec♯`{.Agda} and the equality of relations transported by `subst`{.Agda}.
<!--zh-->
第一个子句如上所述：覆盖在 `rec♯`{.Agda} 之下使用，关系的相等由 `subst`{.Agda} 传输。
<!--ja-->
第一の節は今述べたとおりで、被覆を `rec♯`{.Agda} の下で使い、関係の等しさを `subst`{.Agda} で輸送する。
<!--/-->

```agda
    a' : (x' : X') → ((Σ[ y ∶ Y ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
    a' x' k = rec♯ ⊥ₚ null⊥₀
      (λ v → a (v .fst) λ u → k (u .fst , subst (λ R → ⟨ R (iy (u .fst)) ⟩♯) (v .snd) (u .snd)))
      (H' x')
```

<!--en-->
In the second clause the roles are exchanged. A counterpart `u`{.Agda} of an index `y`{.Agda} in the first family is covered by `H`{.Agda} by an index of the second family with the same relation.
<!--zh-->
第二个子句里角色互换。第一族中指标 `y`{.Agda} 的对应者 `u`{.Agda} 由 `H`{.Agda} 被第二族的一个关系相同的指标覆盖。
<!--ja-->
第二の節では役割が入れ替わる。第一の族における添字 `y`{.Agda} の対応者 `u`{.Agda} は、`H`{.Agda} により、同じ関係をもつ第二の族の添字に被覆される。
<!--/-->

```agda
    b' : (y : Y) → ((Σ[ x' ∶ X' ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
    b' y k = b y λ u → rec♯ ⊥ₚ null⊥₀
      (λ v → k (v .fst , subst (λ R → ⟨ R (iy y) ⟩♯) (sym (v .snd)) (u .snd)))
      (H (u .fst))
```

<!--en-->
**Lemma** (`innerExt→`{.Agda}) The relation defined from the first family implies the relation defined from the second, at every set `y`{.Agda}. The statement is a proposition, so `elimProp`{.Agda} applies. The case of a presented set is `fwd`{.Agda}, and the case of a glued set is the induction hypothesis at each proof.
<!--zh-->
**引理** (`innerExt→`{.Agda}) 在每个集合 `y`{.Agda} 处，由第一族定义的关系蕴涵由第二族定义的关系。该陈述是命题，所以 `elimProp`{.Agda} 适用。呈现集合的情形是 `fwd`{.Agda}，粘合集合的情形是在每个证明处的归纳假设。
<!--ja-->
**補題** (`innerExt→`{.Agda}) 第一の族から定まる関係は、すべての集合 `y`{.Agda} で、第二の族から定まる関係を含意する。主張は命題なので `elimProp`{.Agda} が使える。提示された集合の場合は `fwd`{.Agda}、貼り合わせた集合の場合は各証明での帰納法の仮定である。
<!--/-->

```agda
  innerExt→ : (y : V♯) → ⟨ Inner.inner X r y ⟩♯ → ⟨ Inner.inner X' r' y ⟩♯
  innerExt→ = elimProp (λ y → isPropΠ λ _ → ⟨ Inner.inner X' r' y .fst ⟩isProp)
    (λ Y iy _ → fwd Y iy)
    (λ P d h ih s p → ih p (s p))
```

</div>
</details>

<!--en-->
**Lemma** (`innerExt`{.Agda}) If two families of relations cover each other in the sense of the sheaf existential, the relations they define are equal. The two implications are `innerExt→`{.Agda} and the same lemma with the families and the hypotheses exchanged, and they give an equality of small truth values by `Ω♯≡`{.Agda}.
<!--zh-->
**引理** (`innerExt`{.Agda}) 若两族关系在层化存在量化的意义下相互覆盖，则它们定义的关系相等。两个蕴涵是 `innerExt→`{.Agda} 以及把两族与两个假设互换后的同一引理，并由 `Ω♯≡`{.Agda} 给出小真值的相等。
<!--ja-->
**補題** (`innerExt`{.Agda}) 関係の二つの族が層化存在量化の意味で互いに被覆しあうなら、それらが定める関係は等しい。二つの含意は `innerExt→`{.Agda} と、族と仮定を入れ替えた同じ補題であり、`Ω♯≡`{.Agda} が小さな真理値の等しさを与える。
<!--/-->

```agda
private
  innerExt : (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω♯ ℓ)
             (H  : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ])
             (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ])
           → (y : V♯) → Inner.inner X r y ≡ Inner.inner X' r' y
```

<!--en-->
**Proof** Both implications are instances of `innerExt→`{.Agda}.
<!--zh-->
**证明** 两个蕴涵都是 `innerExt→`{.Agda} 的实例。
<!--ja-->
**証明** 二つの含意はどちらも `innerExt→`{.Agda} の例である。
<!--/-->

```agda
  innerExt X r X' r' H H' y =
    Ω♯≡ (InnerExt.innerExt→ X r X' r' H H' y) (InnerExt.innerExt→ X' r' X r H' H y)
```

<!--en-->
### The bisimulation

Now `x ~ y`{.Agda} is defined by recursion on `x`{.Agda}. For a presented set `sett X ix`{.Agda} it is `inner`{.Agda} for the family of relations `ix x ~_`{.Agda}, which the recursion has already defined. The path constructor `seteq`{.Agda} is handled by `innerExt`{.Agda}, once the covering of the two presentations is converted from fibres of the indexing maps into equalities of relations.
<!--zh-->
### 互模拟

现在 `x ~ y`{.Agda} 对 `x`{.Agda} 递归地定义。对呈现的集合 `sett X ix`{.Agda}，它是以关系族 `ix x ~_`{.Agda} 为参数的 `inner`{.Agda}，这些关系已由递归定义好。路径构造子 `seteq`{.Agda} 由 `innerExt`{.Agda} 处理，前提是先把两个呈现的覆盖从指标映射的纤维转换成关系的相等。
<!--ja-->
### 双模倣

さて `x ~ y`{.Agda} は `x`{.Agda} に関する再帰で定義される。提示された集合 `sett X ix`{.Agda} では、再帰が既に定義した関係の族 `ix x ~_`{.Agda} に対する `inner`{.Agda} である。経路の構成子 `seteq`{.Agda} は `innerExt`{.Agda} で扱われ、そのために二つの提示の被覆を、添字づけの写像のファイバーから関係の等しさへ変換する。
<!--/-->

<!--en-->
**Definition** (`_~_`{.Agda}) The bisimulation of two sets is a small truth value. For a presented first set it is the relation `inner`{.Agda} of the family `ix x ~_`{.Agda}.
<!--zh-->
**定义** (`_~_`{.Agda}) 两个集合的互模拟是一个小真值。对呈现的第一个集合，它是关系族 `ix x ~_`{.Agda} 的关系 `inner`{.Agda}。
<!--ja-->
**定義** (`_~_`{.Agda}) 二つの集合の双模倣は小さな真理値である。提示された第一の集合では、それは関係の族 `ix x ~_`{.Agda} の関係 `inner`{.Agda} である。
<!--/-->

```agda
infix 20 _~_
_~_ : V♯ → V♯ → Ω♯ ℓ
sett X ix ~ y = Inner.inner X (λ x → ix x ~_) y
```

<!--en-->
On the path constructor `seteq`{.Agda}, the relation does not depend on the presentation, by `innerExt`{.Agda}. Its two covering hypotheses `H`{.Agda} and `H'`{.Agda} are built in the `where` block from the covering of the presentations that `seteq`{.Agda} provides.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，由 `innerExt`{.Agda}，关系不依赖于呈现。它的两个覆盖假设 `H`{.Agda} 与 `H'`{.Agda} 在 `where` 块中由 `seteq`{.Agda} 提供的呈现覆盖构造出来。
<!--ja-->
経路の構成子 `seteq`{.Agda} の上では、`innerExt`{.Agda} により、関係は提示に依存しない。二つの被覆の仮定 `H`{.Agda} と `H'`{.Agda} は、`where` ブロックで、`seteq`{.Agda} が与える提示の被覆から作られる。
<!--/-->

```agda
seteq X X' ix ix' f g i ~ y =
  innerExt X (λ x → ix x ~_) X' (λ x' → ix' x' ~_) H H' y i
  where
```

<!--en-->
The hypothesis `H`{.Agda} turns the covering `f x`{.Agda} of an element of `ix`{.Agda} by `ix'`{.Agda}, stated through fibres, into a covering of relations: a path `ix' x' ≡ ix x`{.Agda} gives the path of relations `λ j z → p j ~ z`{.Agda}.
<!--zh-->
假设 `H`{.Agda} 把用纤维陈述的、`ix'`{.Agda} 对 `ix`{.Agda} 的一个取值的覆盖 `f x`{.Agda}，转换成关系的覆盖：路径 `ix' x' ≡ ix x`{.Agda} 给出关系的路径 `λ j z → p j ~ z`{.Agda}。
<!--ja-->
仮定 `H`{.Agda} は、ファイバーで述べられた `ix`{.Agda} の値の `ix'`{.Agda} による被覆 `f x`{.Agda} を、関係の被覆へ変える。経路 `ix' x' ≡ ix x`{.Agda} が関係の経路 `λ j z → p j ~ z`{.Agda} を与える。
<!--/-->

```agda
  H : (x : X) → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
  H x = localRec (f x)
    where
```

<!--en-->
The conversion `localRec`{.Agda} is a recursion on the three constructors of the sheaf existential. The witness is mapped along the path, and the cases `squash♯`{.Agda} and `irrefutable♯`{.Agda} are carried through.
<!--zh-->
转换 `localRec`{.Agda} 是对层化存在量化的三个构造子的递归。见证沿路径映射，`squash♯`{.Agda} 与 `irrefutable♯`{.Agda} 两种情形则逐一带过。
<!--ja-->
変換 `localRec`{.Agda} は、層化存在量化の三つの構成子に関する再帰である。証人は経路に沿って写され、`squash♯`{.Agda} と `irrefutable♯`{.Agda} の場合はそのまま持ち越される。
<!--/-->

```agda
    localRec : ∥ fiber ix' (ix x) ∥♯[ ℓ ] → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
    localRec ∣ x' , p ∣♯ = ∣ x' , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (irrefutable♯ P d h) = irrefutable♯ P d (λ p → localRec (h p))
```

<!--en-->
The hypothesis `H'`{.Agda} is the same construction in the other direction.
<!--zh-->
假设 `H'`{.Agda} 是反方向的同一构造。
<!--ja-->
仮定 `H'`{.Agda} は、逆向きの同じ構成である。
<!--/-->

```agda
  H' : (x' : X') → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
  H' x' = localRec (g x')
    where
```

<!--en-->
Its conversion `localRec`{.Agda} is the same recursion for the covering in the other direction.
<!--zh-->
它的转换 `localRec`{.Agda} 是对另一方向覆盖的同一递归。
<!--ja-->
その変換 `localRec`{.Agda} は、逆向きの被覆に対する同じ再帰である。
<!--/-->

```agda
    localRec : ∥ fiber ix (ix' x') ∥♯[ ℓ ] → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
    localRec ∣ x , p ∣♯ = ∣ x , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (irrefutable♯ P d h) = irrefutable♯ P d (λ p → localRec (h p))
```

<!--en-->
For a glued first set, the bisimulation is the gluing of the bisimulations of the parts, and the path constructor `glue-β`{.Agda} is handled by the law of gluing.
<!--zh-->
对粘合的第一个集合，互模拟是各部分互模拟的粘合，而路径构造子 `glue-β`{.Agda} 由粘合的定律处理。
<!--ja-->
貼り合わせた第一の集合では、双模倣は各部分の双模倣の貼り合わせであり、経路の構成子 `glue-β`{.Agda} は貼り合わせの法則で扱われる。
<!--/-->

```agda
glue P d h ~ y = glue₀ P d (λ p → h p ~ y)
glue-β P d h p i ~ y = glue₀-β P d (λ p → h p ~ y) p i
```

<!--en-->
The separation constructor `sep`{.Agda} uses `sep₀`{.Agda}, and `trunc`{.Agda} uses that `Ω♯ ℓ`{.Agda} is a set.
<!--zh-->
分离构造子 `sep`{.Agda} 用 `sep₀`{.Agda}，`trunc`{.Agda} 则用 `Ω♯ ℓ`{.Agda} 是集合这一事实。
<!--ja-->
分離の構成子 `sep`{.Agda} には `sep₀`{.Agda} を使い、`trunc`{.Agda} には `Ω♯ ℓ`{.Agda} が集合であることを使う。
<!--/-->

```agda
sep P d x x' k i ~ y = sep₀ P d (x ~ y) (x' ~ y) (λ p j → k p j ~ y) i
trunc x x' p q i j ~ y = isSetHProp♯ ℓ ℓ (x ~ y) (x' ~ y) (λ k → p k ~ y) (λ k → q k ~ y) i j
```

<!--en-->
### Bisimilarity is equality

It remains to show that the bisimulation is equality. We need reflexivity and the converse step `~→≡`{.Agda}, and first a lemma that computes the bisimulation to a glued set.
<!--zh-->
### 互模拟就是相等

剩下要证明互模拟就是相等。我们需要自反性与反向的一步 `~→≡`{.Agda}，并先给出一条计算到粘合集合的互模拟的引理。
<!--ja-->
### 双模倣は等しさである

双模倣が等しさであることを示すことが残っている。反射性と逆向きの段 `~→≡`{.Agda} が必要で、その前に貼り合わせた集合への双模倣を計算する補題を示す。
<!--/-->

<!--en-->
**Lemma** (`~glue`{.Agda}) The bisimulation to a glued set is the gluing of the bisimulations to its parts.
<!--zh-->
**引理** (`~glue`{.Agda}) 到粘合集合的互模拟，是到各部分的互模拟的粘合。
<!--ja-->
**補題** (`~glue`{.Agda}) 貼り合わせた集合への双模倣は、その各部分への双模倣の貼り合わせである。
<!--/-->

```agda
private
  ~glue : (x : V♯) (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
        → (x ~ glue P d h) ≡ glue₀ P d (λ p → x ~ h p)
```

<!--en-->
**Proof** The statement is a proposition about `x`{.Agda}, so `elimProp`{.Agda} applies. For a presented `x`{.Agda} both sides agree by computation, since `inner`{.Agda} is defined by recursion on the second argument and `glue₀`{.Agda} is its clause for `glue`{.Agda}. For a glued `x`{.Agda}, both sides are glued over two irrefutable propositions, and the induction hypothesis identifies the inner parts. The remaining step exchanges the order of the two universal quantifications over proofs (`Ω♯≡`{.Agda}).
<!--zh-->
**证明** 该陈述是关于 `x`{.Agda} 的命题，所以 `elimProp`{.Agda} 适用。对呈现的 `x`{.Agda}，两边按计算一致，因为 `inner`{.Agda} 是对第二个参数递归定义的，而 `glue₀`{.Agda} 是它对 `glue`{.Agda} 的子句。对粘合的 `x`{.Agda}，两边都是在两个不可反驳命题上的粘合，归纳假设等同内部各部分。余下的一步交换两个对证明的全称量化的次序 (`Ω♯≡`{.Agda})。
<!--ja-->
**証明** 主張は `x`{.Agda} についての命題なので `elimProp`{.Agda} が使える。提示された `x`{.Agda} では、`inner`{.Agda} が第二引数に関する再帰で定義され、`glue₀`{.Agda} がその `glue`{.Agda} に対する節なので、両辺は計算によって一致する。貼り合わせた `x`{.Agda} では、両辺は二つの反論不能な命題にわたる貼り合わせであり、帰納法の仮定が内側の各部分を同一視する。残る段は、証明にわたる二つの全称量化の順序の交換である (`Ω♯≡`{.Agda})。
<!--/-->

```agda
  ~glue = elimProp (λ x → isPropΠ3 λ P d h → isSetHProp♯ ℓ ℓ _ _)
    (λ X ix _ P d h → refl)
    (λ Q e h' ih P d h →
      cong (glue₀ Q e) (funExt λ q → ih q P d h)
      ∙ Ω♯≡ (λ s p q → s q p) (λ s q p → s p q))
```

<!--en-->
**Lemma** (`~refl`{.Agda}) Every set is bisimilar to itself.
<!--zh-->
**引理** (`~refl`{.Agda}) 每个集合都与自身互模拟。
<!--ja-->
**補題** (`~refl`{.Agda}) すべての集合は自分自身と双模倣である。
<!--/-->

```agda
  ~refl : (x : V♯) → ⟨ x ~ x ⟩♯
```

<!--en-->
**Proof** By `elimProp`{.Agda}. For a presented set, each index is its own counterpart, and the induction hypothesis `ih x`{.Agda} for the set `ix x`{.Agda} supplies it in both clauses, under the double negation. For a glued set, the bisimulation to itself unfolds to a universal quantification over proofs `p`{.Agda}. For each `p`{.Agda}, `~glue`{.Agda} rewrites the bisimulation of `h p`{.Agda} to the glued set as a gluing of bisimulations to the parts, and for another proof `p'`{.Agda} we transport the induction hypothesis, since `P`{.Agda} is a proposition.
<!--zh-->
**证明** 用 `elimProp`{.Agda}。对呈现的集合，每个指标是它自己的对应者，集合 `ix x`{.Agda} 的归纳假设 `ih x`{.Agda} 在两个子句中都在双重否定之下提供它。对粘合的集合，它与自身的互模拟展开为对证明 `p`{.Agda} 的全称量化。对每个 `p`{.Agda}，`~glue`{.Agda} 把 `h p`{.Agda} 到粘合集合的互模拟改写为到各部分的互模拟的粘合；对另一个证明 `p'`{.Agda}，因为 `P`{.Agda} 是命题，我们传输归纳假设。
<!--ja-->
**証明** `elimProp`{.Agda} による。提示された集合では、各添字が自分自身の対応者であり、集合 `ix x`{.Agda} についての帰納法の仮定 `ih x`{.Agda} が、二重否定の下で両方の節にそれを与える。貼り合わせた集合では、自分自身への双模倣は証明 `p`{.Agda} にわたる全称量化に展開される。各 `p`{.Agda} について、`~glue`{.Agda} が貼り合わせた集合への `h p`{.Agda} の双模倣を各部分への双模倣の貼り合わせに書き換え、別の証明 `p'`{.Agda} に対しては、`P`{.Agda} が命題なので帰納法の仮定を輸送する。
<!--/-->

```agda
  ~refl = elimProp (λ x → ⟨ (x ~ x) .fst ⟩isProp)
    (λ X ix ih → (λ x k → k (x , ih x)) , (λ x k → k (x , ih x)))
    (λ P d h ih p → subst ⟨_⟩♯ (sym (~glue (h p) P d h))
       (λ p' → subst (λ z → ⟨ h p ~ z ⟩♯) (cong h (⟨ P ⟩isProp p p')) (ih p)))
```

<!--en-->
**Lemma** (`≡→~`{.Agda}) Equal sets are bisimilar: transport reflexivity along the path.
<!--zh-->
**引理** (`≡→~`{.Agda}) 相等的集合互模拟：沿路径传输自反性。
<!--ja-->
**補題** (`≡→~`{.Agda}) 等しい集合は双模倣である。経路に沿って反射性を輸送する。
<!--/-->

```agda
≡→~ : {x y : V♯} → x ≡ y → ⟨ x ~ y ⟩♯
≡→~ {x} p = subst (λ z → ⟨ x ~ z ⟩♯) p (~refl x)
```

<!--en-->
**Lemma** (`~→≡`{.Agda}) Bisimilar sets are equal. This is the converse step, and it is where double negation is turned back into the sheaf existential. The statement is a proposition by `trunc`{.Agda}, so we eliminate on both sets with `elimProp`{.Agda}.
<!--zh-->
**引理** (`~→≡`{.Agda}) 互模拟的集合相等。这是反向的一步，双重否定正是在这里被重新变回层化存在量化。该陈述由 `trunc`{.Agda} 是命题，所以我们用 `elimProp`{.Agda} 对两个集合都消去。
<!--ja-->
**補題** (`~→≡`{.Agda}) 双模倣な集合は等しい。これが逆向きの段であり、二重否定が層化存在量化へ戻される箇所である。主張は `trunc`{.Agda} により命題なので、`elimProp`{.Agda} で両方の集合について除去する。
<!--/-->

```agda
~→≡ : (x y : V♯) → ⟨ x ~ y ⟩♯ → x ≡ y
```

<!--en-->
**Proof** There are three cases, and the first is a glued first set.
<!--zh-->
**证明** 有三种情形，第一种是第一个集合为粘合集合。
<!--ja-->
**証明** 三つの場合があり、第一は第一の集合が貼り合わせたものである場合である。
<!--/-->

```agda
~→≡ = elimProp (λ x → isPropΠ2 λ y _ → trunc x y) settCase glueCase
  where
```

<!--en-->
The bisimulation of a glued set to `y`{.Agda} is the universal quantification, over proofs `p`{.Agda}, of the bisimulations of the parts to `y`{.Agda}. The induction hypothesis then gives a path from each `h p`{.Agda} to `y`{.Agda}, and the separation constructor `sep`{.Agda} combines them with `glue-β`{.Agda}.
<!--zh-->
粘合集合与 `y`{.Agda} 的互模拟，是对证明 `p`{.Agda} 所取的、各部分与 `y`{.Agda} 的互模拟的全称量化。归纳假设于是给出每个 `h p`{.Agda} 到 `y`{.Agda} 的路径，而分离构造子 `sep`{.Agda} 借助 `glue-β`{.Agda} 把它们合成起来。
<!--ja-->
貼り合わせた集合と `y`{.Agda} の双模倣は、証明 `p`{.Agda} にわたる、各部分と `y`{.Agda} の双模倣の全称量化である。帰納法の仮定が各 `h p`{.Agda} から `y`{.Agda} への経路を与え、分離の構成子 `sep`{.Agda} が `glue-β`{.Agda} を使ってそれらを組み合わせる。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) (y : V♯) → ⟨ h p ~ y ⟩♯ → h p ≡ y)
           → (y : V♯) → ⟨ glue P d h ~ y ⟩♯ → glue P d h ≡ y
  glueCase P d h ih y s = sep P d (glue P d h) y λ p → glue-β P d h p ∙ ih p y (s p)
```

<!--en-->
The second case is a presented first set `sett X ix`{.Agda}, for which we eliminate on `y`{.Agda} again.
<!--zh-->
第二种情形是第一个集合为呈现集合 `sett X ix`{.Agda}，这时我们再对 `y`{.Agda} 消去。
<!--ja-->
第二の場合は第一の集合が提示された集合 `sett X ix`{.Agda} である場合で、このとき再び `y`{.Agda} について除去する。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯)
           → ((x : X) (y : V♯) → ⟨ ix x ~ y ⟩♯ → ix x ≡ y)
           → (y : V♯) → ⟨ sett X ix ~ y ⟩♯ → sett X ix ≡ y
  settCase X ix ih = elimProp (λ y → isPropΠ λ _ → trunc _ y) settsett settglue
    where
```

<!--en-->
When `y`{.Agda} is also presented, `sett Y iy`{.Agda}, the bisimulation is a pair `(a , b)`{.Agda} of the two clauses, and the constructor `seteq`{.Agda} asks for a covering in each direction.
<!--zh-->
当 `y`{.Agda} 也是呈现集合 `sett Y iy`{.Agda} 时，互模拟是两个子句构成的对 `(a , b)`{.Agda}，而构造子 `seteq`{.Agda} 要求每个方向上的覆盖。
<!--ja-->
`y`{.Agda} も提示された集合 `sett Y iy`{.Agda} であるとき、双模倣は二つの節の対 `(a , b)`{.Agda} であり、構成子 `seteq`{.Agda} は各向きの被覆を要求する。
<!--/-->

```agda
    settsett : (Y : Type ℓ) (iy : Y → V♯) → ((y : Y) → ⟨ sett X ix ~ iy y ⟩♯ → sett X ix ≡ iy y)
             → ⟨ sett X ix ~ sett Y iy ⟩♯ → sett X ix ≡ sett Y iy
    settsett Y iy _ (a , b) = seteq X Y ix iy fw bw
      where
```

<!--en-->
The covering `fw`{.Agda} of an element `ix x`{.Agda} is a sheaf existential. The first clause gives, for `x`{.Agda}, the double negation of an existence of a bisimilar index, and the constructor `irrefutable♯`{.Agda} of the sheaf existential turns this irrefutability into the existential itself. Each actual index `u`{.Agda} yields the path `ix x ≡ iy (u .fst)`{.Agda} by the induction hypothesis.
<!--zh-->
元素 `ix x`{.Agda} 的覆盖 `fw`{.Agda} 是层化存在量化。第一个子句对 `x`{.Agda} 给出「存在互模拟的指标」的双重否定，层化存在量化的构造子 `irrefutable♯`{.Agda} 把这一不可反驳性变成存在量化本身。每个实际的指标 `u`{.Agda} 由归纳假设给出路径 `ix x ≡ iy (u .fst)`{.Agda}。
<!--ja-->
要素 `ix x`{.Agda} の被覆 `fw`{.Agda} は層化存在量化である。第一の節は `x`{.Agda} に対し、双模倣な添字の存在の二重否定を与え、層化存在量化の構成子 `irrefutable♯`{.Agda} がこの反論不能性を存在そのものに変える。実際の添字 `u`{.Agda} はそれぞれ、帰納法の仮定により経路 `ix x ≡ iy (u .fst)`{.Agda} を与える。
<!--/-->

```agda
      fw : (x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ]
      fw x = irrefutable♯ ∥ Σ[ y ∶ Y ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → a x λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , sym (ih x (iy (u .fst)) (u .snd)) ∣♯)
```

<!--en-->
The covering `bw`{.Agda} in the other direction is symmetric, using the second clause.
<!--zh-->
另一方向的覆盖 `bw`{.Agda} 是对称的，用的是第二个子句。
<!--ja-->
逆向きの被覆 `bw`{.Agda} は対称的であり、第二の節を使う。
<!--/-->

```agda
      bw : (y : Y) → ∥ fiber ix (iy y) ∥♯[ ℓ ]
      bw y = irrefutable♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → b y λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , ih (u .fst) (iy y) (u .snd) ∣♯)
```

<!--en-->
The third case is a presented first set and a glued `y`{.Agda}. The bisimulation is then a universal quantification over proofs, the induction hypothesis gives a path to each `h p`{.Agda}, and `sep`{.Agda} concludes.
<!--zh-->
第三种情形是第一个集合为呈现集合而 `y`{.Agda} 为粘合集合。这时互模拟是对证明的全称量化，归纳假设给出到每个 `h p`{.Agda} 的路径，由 `sep`{.Agda} 完成。
<!--ja-->
第三の場合は、第一の集合が提示されたもので `y`{.Agda} が貼り合わせたものである場合である。このとき双模倣は証明にわたる全称量化であり、帰納法の仮定が各 `h p`{.Agda} への経路を与え、`sep`{.Agda} が結論する。
<!--/-->

```agda
    settglue : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ sett X ix ~ h p ⟩♯ → sett X ix ≡ h p)
             → ⟨ sett X ix ~ glue P d h ⟩♯ → sett X ix ≡ glue P d h
    settglue P d h ihy s = sep P d (sett X ix) (glue P d h) λ p → ihy p (s p) ∙ sym (glue-β P d h p)
```

<!--en-->
**Theorem** (`≡≃~`{.Agda}) Equality of sets is equivalent to their bisimilarity. Both sides are propositions, and `≡→~`{.Agda} and `~→≡`{.Agda} are the two implications.
<!--zh-->
**定理** (`≡≃~`{.Agda}) 集合之间的相等等价于它们的互模拟。两边都是命题，`≡→~`{.Agda} 与 `~→≡`{.Agda} 是两个蕴涵。
<!--ja-->
**定理** (`≡≃~`{.Agda}) 集合の間の等しさは、それらの双模倣と同値である。両辺とも命題であり、`≡→~`{.Agda} と `~→≡`{.Agda} が二つの含意である。
<!--/-->

```agda
≡≃~ : (x y : V♯) → (x ≡ y) ≃ ⟨ x ~ y ⟩♯
≡≃~ x y = propBiimpl→Equiv (trunc x y) ⟨ (x ~ y) .fst ⟩isProp ≡→~ (~→≡ x y)
```

<!--en-->
**Corollary** (`locallySmall`{.Agda}) Equality of sets has a small copy: the bisimulation `x ~ y`{.Agda} is a proposition at level `ℓ`{.Agda} equivalent to the path type. The hierarchy is therefore locally small, with no assumption.
<!--zh-->
**推论** (`locallySmall`{.Agda}) 集合之间的相等有一个小副本：互模拟 `x ~ y`{.Agda} 是等级 `ℓ`{.Agda} 上与路径类型等价的命题。因此[层级]{.term-ref #hierarchy}是局部小的，无需任何假设。
<!--ja-->
**系** (`locallySmall`{.Agda}) 集合の間の等しさには小さな複製がある。双模倣 `x ~ y`{.Agda} は、経路の型と同値なレベル `ℓ`{.Agda} の命題である。したがって階層は、仮定なしに局所的に小さい。
<!--/-->

```agda
locallySmall : (x y : V♯) → hasSize ℓ (Path♯ x y)
locallySmall x y = (x ~ y) .fst , ≡≃~ x y
```

<!--en-->
## Small membership

Membership is small as well. A set `z`{.Agda} belongs to `sett X ix`{.Agda} when it is, in the sense of the sheaf existential, a value of the family. We show that this is equivalent to the double negation of the existence of an index whose value is bisimilar to `z`{.Agda}, a small truth value. The statement for glued sets then follows by `elimProp`{.Agda}.
<!--zh-->
## 小成员关系

成员关系同样是小的。集合 `z`{.Agda} 属于 `sett X ix`{.Agda}，当且仅当它在层化存在量化的意义下是该族的取值。我们证明这等价于「存在一个其取值与 `z`{.Agda} 互模拟的指标」的双重否定，这是一个小真值。对粘合集合的陈述随后由 `elimProp`{.Agda} 得到。
<!--ja-->
## 小さな帰属

帰属もまた小さい。集合 `z`{.Agda} が `sett X ix`{.Agda} に属するとは、層化存在量化の意味でそれが族の値であることである。これが、値が `z`{.Agda} と双模倣であるような添字の存在の二重否定、すなわち小さな真理値と同値であることを示す。貼り合わせた集合についての主張は、そのあと `elimProp`{.Agda} から従う。
<!--/-->

<!--en-->
**Lemma** (`∈sett≃`{.Agda}) Membership in a presented set is equivalent to the double negation of the existence of an index whose value is bisimilar to `z`{.Agda}. Both sides are propositions, so it is enough to give an implication in each direction (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
**引理** (`∈sett≃`{.Agda}) 属于呈现集合，等价于「存在一个其取值与 `z`{.Agda} 互模拟的指标」的双重否定。两边都是命题，所以只需给出每个方向的蕴涵 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
**補題** (`∈sett≃`{.Agda}) 提示された集合への帰属は、値が `z`{.Agda} と双模倣であるような添字の存在の二重否定と同値である。両辺とも命題なので、各向きの含意を与えれば足りる (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
private
  ∈sett≃ : (z : V♯) (X : Type ℓ) (ix : X → V♯)
         → (z ∈ᵗ sett X ix) ≃ ⟨ nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯
  ∈sett≃ z X ix = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) to from
    where
```

<!--en-->
Let a membership `m`{.Agda} and a refutation `k`{.Agda} of the existence be given. Eliminating the sheaf existential into the null empty type gives an index with a path to `z`{.Agda}, which `≡→~`{.Agda} turns into a bisimilarity, and `k`{.Agda} refutes it.
<!--zh-->
给定成员关系 `m`{.Agda} 与对该存在的反驳 `k`{.Agda}。把层化存在量化消去到零化的空类型，得到一个带有通往 `z`{.Agda} 的路径的指标，`≡→~`{.Agda} 把它变成互模拟，于是 `k`{.Agda} 反驳了它。
<!--ja-->
帰属 `m`{.Agda} と、その存在の反証 `k`{.Agda} が与えられたとする。層化存在量化を零化的な空型へ除去すると、`z`{.Agda} への経路をもつ添字が得られ、`≡→~`{.Agda} がそれを双模倣に変え、`k`{.Agda} がそれを反証する。
<!--/-->

```agda
    to : z ∈ᵗ sett X ix → ((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀
    to m k = rec♯ ⊥ₚ null⊥₀ (λ u → k (u .fst , ≡→~ (u .snd))) m
```

<!--en-->
In the other direction the double negation is turned into the sheaf existential. The truncated existence of a bisimilar index is irrefutable, which is the hypothesis, so `irrefutable♯`{.Agda} applies. An actual bisimilar index `u`{.Agda} gives a path to `z`{.Agda} by `~→≡`{.Agda}.
<!--zh-->
反方向则把双重否定变成层化存在量化。互模拟指标的截断存在量化是不可反驳的，这正是假设，所以 `irrefutable♯`{.Agda} 适用。一个实际的互模拟指标 `u`{.Agda} 由 `~→≡`{.Agda} 给出通往 `z`{.Agda} 的路径。
<!--ja-->
逆向きには、二重否定を層化存在量化に変える。双模倣な添字の切り詰められた存在は反論不能であり、これが仮定なので `irrefutable♯`{.Agda} が使える。実際の双模倣な添字 `u`{.Agda} は、`~→≡`{.Agda} により `z`{.Agda} への経路を与える。
<!--/-->

```agda
    from : (((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀) → z ∈ᵗ sett X ix
    from nnu = irrefutable♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯ ∥ₚ (λ k → nnu λ u → k ∣ u ∣₁)
      (rec₁ squash♯ λ u → ∣ u .fst , ~→≡ _ _ (u .snd) ∣♯)
```

<!--en-->
**Theorem** (`∈-small`{.Agda}) Membership has a small copy: for sets `z`{.Agda} and `v`{.Agda}, the underlying proposition of `z ∈ v`{.Agda} is equivalent to a proposition at level `ℓ`{.Agda}. Having a small copy is a proposition (`isPropHasSize`{.Agda}), so `elimProp`{.Agda} applies to `v`{.Agda}. For a presented set the copy is the double negation in `∈sett≃`{.Agda}, and for a glued set it is the universal quantification over proofs of the small copies for the parts, which are equivalent by `equivΠCod`{.Agda}.

Performance note: `∈-small`{.Agda} is sealed with `opaque`{.Agda} where it is defined. When it was transparent, its `elimProp`{.Agda} body was unfolded at every comparison of small memberships between projected members, and one consumer went from 0.4 s to 9.7 s.
<!--zh-->
**定理** (`∈-small`{.Agda}) 成员关系有一个小副本：对集合 `z`{.Agda} 与 `v`{.Agda}，`z ∈ v`{.Agda} 的[底层]{.gloss}命题等价于等级 `ℓ`{.Agda} 上的一个命题。具有小副本是命题 (`isPropHasSize`{.Agda})，所以 `elimProp`{.Agda} 可作用于 `v`{.Agda}。对呈现的集合，副本是 `∈sett≃`{.Agda} 中的双重否定；对粘合集合，它是对证明所取的、各部分小副本的全称量化，它们由 `equivΠCod`{.Agda} 等价。

性能说明：`∈-small`{.Agda} 在定义处用 `opaque`{.Agda} 封住。它透明时，它的 `elimProp`{.Agda} 定义体在每次比较投影元素之间的小成员关系时都被展开，一个使用者因此从 0.4 秒变为 9.7 秒。
<!--ja-->
**定理** (`∈-small`{.Agda}) 帰属には小さな複製がある。集合 `z`{.Agda} と `v`{.Agda} に対し、`z ∈ v`{.Agda} の基礎となる命題は、レベル `ℓ`{.Agda} の命題と同値である。小さな複製をもつことは命題 (`isPropHasSize`{.Agda}) なので、`v`{.Agda} に `elimProp`{.Agda} が使える。提示された集合では複製は `∈sett≃`{.Agda} の二重否定であり、貼り合わせた集合では、各部分の小さな複製の、証明にわたる全称量化である。それらは `equivΠCod`{.Agda} により同値である。

性能についての注記：`∈-small`{.Agda} は定義の場所で `opaque`{.Agda} によって封じられている。透明だったときは、射影した要素の間の小さな帰属を比べるたびにその `elimProp`{.Agda} の本体が展開され、ある使用者は 0.4 秒から 9.7 秒になった。
<!--/-->

```agda
opaque
  ∈-small : (z v : V♯) → hasSize ℓ ((z ∈ v) .fst)
```

<!--en-->
The clauses of the definition are the two cases of `elimProp`{.Agda}.
<!--zh-->
该定义的两个子句是 `elimProp`{.Agda} 的两种情形。
<!--ja-->
定義の節は `elimProp`{.Agda} の二つの場合である。
<!--/-->

```agda
  ∈-small z = elimProp (λ v → isPropHasSize ℓ ((z ∈ v) .fst))
    (λ X ix _ → nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) .fst , ∈sett≃ z X ix)
    (λ P d h ih → (∀[ p ∶ ⟨ P ⟩ ] ih p .fst) , equivΠCod λ p → ih p .snd)
```

<!--en-->
**Lemma** (`∈-smallNull`{.Agda}) The small copy is itself null. Given proofs of it under every proof of an irrefutable proposition, we transport along the equivalence to membership, use that membership is null, and transport back.
<!--zh-->
**引理** (`∈-smallNull`{.Agda}) 这个小副本本身是零化的。给定在不可反驳命题每个证明之下的副本的证明，我们沿等价传输到成员关系，用成员关系是零化的，再传输回来。
<!--ja-->
**補題** (`∈-smallNull`{.Agda}) 小さな複製それ自身も零化的である。反論不能な命題の各証明のもとでの複製の証明が与えられたとき、同値に沿って帰属へ輸送し、帰属が零化的であることを使い、再び輸送して戻す。
<!--/-->

```agda
∈-smallNull : (z v : V♯) → isNull ℓ (∈-small z v .fst)
∈-smallNull z v P d f = equivFun e ((z ∈ v) .snd P d λ p → invEq e (f p))
  where e = ∈-small z v .snd
```

<!--en-->
## Presentations and separation

Two facts about presentations complete the chapter. Every set is merely presented as a `sett`{.Agda}, and a presented set can be cut down by any small condition, which produces a set whose index type is the subtype of the indices that satisfy it.
<!--zh-->
## 呈现与分离

关于呈现的两个事实结束本章。每个集合都单纯地呈现为一个 `sett`{.Agda}，并且呈现的集合可以按任何小条件缩小，所得的集合以满足该条件的指标所成的子类型为指标类型。
<!--ja-->
## 提示と分離

提示についての二つの事実で本章を完結する。すべての集合は単に `sett`{.Agda} として提示され、提示された集合は任意の小さな条件で切り詰められる。その結果の集合の添字の型は、条件を満たす添字の部分型である。
<!--/-->

<!--en-->
**Definition** (`isPresented`{.Agda}) A set is presented when it is, in the sense of the sheaf existential, equal to some `sett X ix`{.Agda}.
<!--zh-->
**定义** (`isPresented`{.Agda}) 一个集合是呈现的，当且仅当它在层化存在量化的意义下等于某个 `sett X ix`{.Agda}。
<!--ja-->
**定義** (`isPresented`{.Agda}) 集合が提示されているとは、層化存在量化の意味である `sett X ix`{.Agda} に等しいことである。
<!--/-->

```agda
isPresented : V♯ → hProp (ℓ-suc ℓ)
isPresented v = ∥ Σ[ X ∶ Type ℓ ] Σ[ ix ∶ (X → V♯) ] (sett X ix ≡ v) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Theorem** (`presented`{.Agda}) Every set is presented. The statement is a proposition, so `elimProp`{.Agda} applies. A set `sett X ix`{.Agda} is presented by the pair `X`{.Agda}, `ix`{.Agda}. For a glued set, the sheaf existential is null (`null∥∥♯`{.Agda}), so under each proof `p`{.Agda} we may use the presentation of `h p`{.Agda} and transport it along `glue-β`{.Agda}.
<!--zh-->
**定理** (`presented`{.Agda}) 每个集合都是呈现的。该陈述是命题，所以 `elimProp`{.Agda} 适用。集合 `sett X ix`{.Agda} 由对 `X`{.Agda}、`ix`{.Agda} 呈现。对粘合集合，层化存在量化是零化的 (`null∥∥♯`{.Agda})，所以在每个证明 `p`{.Agda} 之下可以使用 `h p`{.Agda} 的呈现，并沿 `glue-β`{.Agda} 传输它。
<!--ja-->
**定理** (`presented`{.Agda}) すべての集合は提示されている。主張は命題なので `elimProp`{.Agda} が使える。集合 `sett X ix`{.Agda} は対 `X`{.Agda}、`ix`{.Agda} によって提示される。貼り合わせた集合では、層化存在量化は零化的 (`null∥∥♯`{.Agda}) なので、各証明 `p`{.Agda} のもとで `h p`{.Agda} の提示を使い、`glue-β`{.Agda} に沿ってそれを輸送できる。
<!--/-->

```agda
presented : (v : V♯) → ⟨ isPresented v ⟩
presented = elimProp (λ v → isPresented v .snd)
  (λ X ix _ → ∣ X , ix , refl ∣♯)
  (λ P d h ih → null∥∥♯ _ P d λ p →
     subst (λ v → ⟨ isPresented v ⟩) (sym (glue-β P d h p)) (ih p))
```

<!--en-->
Fix a condition `φ`{.Agda} on sets valued in the small truth values. Because `φ`{.Agda} is small, the indices `x`{.Agda} of a presentation `ix`{.Agda} for which `φ (ix x)`{.Agda} holds form a type at level `ℓ`{.Agda}, and so they index a set. The module below defines this separation `separate₀`{.Agda} by recursion, and proves that its members are exactly the members of the original set that satisfy `φ`{.Agda}.
<!--zh-->
固定一个取值于小真值的集合上的条件 `φ`{.Agda}。因为 `φ`{.Agda} 是小的，使 `φ (ix x)`{.Agda} 成立的呈现 `ix`{.Agda} 的指标 `x`{.Agda} 构成等级 `ℓ`{.Agda} 上的类型，所以它们可以索引一个集合。下面的模块对递归地定义这一分离 `separate₀`{.Agda}，并证明它的元素恰是原集合中满足 `φ`{.Agda} 的元素。
<!--ja-->
小さな真理値に値をとる集合上の条件 `φ`{.Agda} を固定する。`φ`{.Agda} は小さいので、提示 `ix`{.Agda} の添字 `x`{.Agda} のうち `φ (ix x)`{.Agda} が成り立つものはレベル `ℓ`{.Agda} の型をなし、したがって集合を添字づける。次のモジュールは、この分離 `separate₀`{.Agda} を再帰で定義し、その要素がちょうど元の集合の要素のうち `φ`{.Agda} を満たすものであることを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : V♯ → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Sub`{.Agda}) The subtype of the indices of a presentation whose value satisfies `φ`{.Agda}. It is a type at level `ℓ`{.Agda} because the truth value `φ (ix x)`{.Agda} is small.
<!--zh-->
**构造** (`Sub`{.Agda}) 呈现中其取值满足 `φ`{.Agda} 的指标所成的子类型。它位于等级 `ℓ`{.Agda}，因为真值 `φ (ix x)`{.Agda} 是小的。
<!--ja-->
**構成** (`Sub`{.Agda}) 提示の添字のうち、値が `φ`{.Agda} を満たすものの部分型。真理値 `φ (ix x)`{.Agda} が小さいので、これはレベル `ℓ`{.Agda} の型である。
<!--/-->

```agda
  private
    Sub : (X : Type ℓ) → (X → V♯) → Type ℓ
    Sub X ix = Σ[ x ∶ X ] ⟨ φ (ix x) ⟩♯
```

<!--en-->
**Lemma** (`transfer₀`{.Agda}) The covering of two presentations passes to the subtypes. An index `x`{.Agda} that satisfies `φ`{.Agda} is covered by an index `y`{.Agda} of the other presentation, merely in the sense of the sheaf existential, and `y`{.Agda} satisfies `φ`{.Agda} too, by transporting the proof along the path from `iy y`{.Agda} to `ix x`{.Agda}.
<!--zh-->
**引理** (`transfer₀`{.Agda}) 两个呈现的覆盖传到子类型上。满足 `φ`{.Agda} 的指标 `x`{.Agda} 被另一个呈现的指标 `y`{.Agda} 覆盖，这在层化存在量化的意义下仅仅存在；沿从 `iy y`{.Agda} 到 `ix x`{.Agda} 的路径传输证明，可知 `y`{.Agda} 也满足 `φ`{.Agda}。
<!--ja-->
**補題** (`transfer₀`{.Agda}) 二つの提示の被覆は部分型へ移る。`φ`{.Agda} を満たす添字 `x`{.Agda} は、層化存在量化の意味で単に、他方の提示の添字 `y`{.Agda} に被覆される。証明を `iy y`{.Agda} から `ix x`{.Agda} への経路に沿って輸送すれば、`y`{.Agda} も `φ`{.Agda} を満たす。
<!--/-->

```agda
    transfer₀ : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯}
              → ((x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ])
              → (u : Sub X ix) → ∥ fiber (λ (t : Sub Y iy) → iy (t .fst)) (ix (u .fst)) ∥♯[ ℓ ]
    transfer₀ f u = map♯
      (λ v → (v .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (v .snd)) (u .snd)) , v .snd) (f (u .fst))
```

<!--en-->
**Definition** (`separate₀`{.Agda}) The set of the elements of `v`{.Agda} that satisfy `φ`{.Agda}, defined by recursion on `v`{.Agda}. A presented set is presented by the subtype of the indices.
<!--zh-->
**定义** (`separate₀`{.Agda}) `v`{.Agda} 中满足 `φ`{.Agda} 的元素所成的集合，对 `v`{.Agda} 递归地定义。呈现的集合由指标的子类型呈现。
<!--ja-->
**定義** (`separate₀`{.Agda}) `v`{.Agda} の要素のうち `φ`{.Agda} を満たすものの集合であり、`v`{.Agda} に関する再帰で定義される。提示された集合は、添字の部分型によって提示される。
<!--/-->

```agda
  separate₀ : V♯ → V♯
  separate₀ (sett X ix) = sett (Sub X ix) (λ u → ix (u .fst))
```

<!--en-->
On the path constructor `seteq`{.Agda}, the two subtype presentations are equal by `seteq`{.Agda} again, with the coverings given by `transfer₀`{.Agda}.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，两个子类型呈现再由 `seteq`{.Agda} 相等，覆盖由 `transfer₀`{.Agda} 给出。
<!--ja-->
経路の構成子 `seteq`{.Agda} の上では、二つの部分型の提示は再び `seteq`{.Agda} によって等しく、被覆は `transfer₀`{.Agda} が与える。
<!--/-->

```agda
  separate₀ (seteq X Y ix iy f g i) =
    seteq (Sub X ix) (Sub Y iy) (λ u → ix (u .fst)) (λ u → iy (u .fst)) (transfer₀ f) (transfer₀ g) i
```

<!--en-->
Separation commutes with gluing: the separated glued set is the gluing of the separated parts, and the path constructor `glue-β`{.Agda} is carried over.
<!--zh-->
分离与粘合交换：对粘合集合分离，得到的是各分离后部分的粘合，路径构造子 `glue-β`{.Agda} 也随之带过去。
<!--ja-->
分離は貼り合わせと可換である。貼り合わせた集合の分離は、分離した各部分の貼り合わせであり、経路の構成子 `glue-β`{.Agda} も引き継がれる。
<!--/-->

```agda
  separate₀ (glue P d h) = glue P d (λ p → separate₀ (h p))
  separate₀ (glue-β P d h p i) = glue-β P d (λ p → separate₀ (h p)) p i
```

<!--en-->
The constructors `sep`{.Agda} and `trunc`{.Agda} are carried over in the same way.
<!--zh-->
构造子 `sep`{.Agda} 与 `trunc`{.Agda} 同样地带过去。
<!--ja-->
構成子 `sep`{.Agda} と `trunc`{.Agda} も同じように引き継がれる。
<!--/-->

```agda
  separate₀ (sep P d x y k i) = sep P d (separate₀ x) (separate₀ y) (λ p j → separate₀ (k p j)) i
  separate₀ (trunc x y p q i j) =
    trunc (separate₀ x) (separate₀ y) (λ k → separate₀ (p k)) (λ k → separate₀ (q k)) i j
```

<!--en-->
**Lemma** (`separate₀→`{.Agda}) A member of the separated set is a member of the original set that satisfies `φ`{.Agda}. The statement is a proposition, so `elimProp`{.Agda} applies.
<!--zh-->
**引理** (`separate₀→`{.Agda}) 分离所得集合的元素，是原集合中满足 `φ`{.Agda} 的元素。该陈述是命题，所以 `elimProp`{.Agda} 适用。
<!--ja-->
**補題** (`separate₀→`{.Agda}) 分離した集合の要素は、元の集合の要素で `φ`{.Agda} を満たすものである。主張は命題なので `elimProp`{.Agda} が使える。
<!--/-->

```agda
  separate₀→ : (z v : V♯) → z ∈ᵗ separate₀ v → (z ∈ᵗ v) × ⟨ φ z ⟩♯
```

<!--en-->
**Proof** Eliminate on the set, with one case for presented sets and one for glued sets.
<!--zh-->
**证明** 对集合消去，呈现集合与粘合集合各有一种情形。
<!--ja-->
**証明** 集合について除去し、提示された集合と貼り合わせた集合に一つずつ場合がある。
<!--/-->

```agda
  separate₀→ z = elimProp (λ v → isPropΠ λ _ → isProp× (isProp∈ᵗ z v) ⟨ φ z .fst ⟩isProp)
    settCase glueCase
    where
```

<!--en-->
For a presented set, a member of the subtype presentation is, in the sense of the sheaf existential, an element `ix x`{.Agda} with `φ (ix x)`{.Agda}. The conclusion is a conjunction of null propositions, so `rec♯`{.Agda} lets us use an actual index. It gives membership in the original set, and `φ z`{.Agda} by transport along the path.
<!--zh-->
对呈现的集合，子类型呈现的元素在层化存在量化的意义下是满足 `φ (ix x)`{.Agda} 的元素 `ix x`{.Agda}。结论是零化命题的合取，所以 `rec♯`{.Agda} 允许我们使用一个实际的指标。它给出属于原集合，并沿路径传输得到 `φ z`{.Agda}。
<!--ja-->
提示された集合では、部分型の提示の要素は、層化存在量化の意味で、`φ (ix x)`{.Agda} を満たす要素 `ix x`{.Agda} である。結論は零化命題の連言なので、`rec♯`{.Agda} により実際の添字を使える。それが元の集合への帰属を与え、経路に沿った輸送で `φ z`{.Agda} が得られる。
<!--/-->

```agda
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ separate₀ (sett X ix) → (z ∈ᵗ sett X ix) × ⟨ φ z ⟩♯
    settCase X ix _ = rec♯ ((z ∈ sett X ix) .fst ∧ φ z .fst)
      (null∧ ℓ ((z ∈ sett X ix) .fst) (φ z .fst) ((z ∈ sett X ix) .snd) (φ z .snd))
      λ u → ∣ u .fst .fst , u .snd ∣♯ , subst (λ w → ⟨ φ w ⟩♯) (u .snd) (u .fst .snd)
```

<!--en-->
For a glued set, membership in the separated set is a universal quantification over proofs `p`{.Agda}. The induction hypothesis gives membership in each `h p`{.Agda}, and `φ z`{.Agda} holds outright because it is null.
<!--zh-->
对粘合集合，属于分离所得集合是对证明 `p`{.Agda} 的全称量化。归纳假设给出属于每个 `h p`{.Agda}，而 `φ z`{.Agda} 因为是零化的，所以直接成立。
<!--ja-->
貼り合わせた集合では、分離した集合への帰属は証明 `p`{.Agda} にわたる全称量化である。帰納法の仮定が各 `h p`{.Agda} への帰属を与え、`φ z`{.Agda} は零化的なので無条件に成り立つ。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ separate₀ (h p) → (z ∈ᵗ h p) × ⟨ φ z ⟩♯)
             → z ∈ᵗ separate₀ (glue P d h) → (z ∈ᵗ glue P d h) × ⟨ φ z ⟩♯
    glueCase P d h ih m = (λ p → ih p (m p) .fst) , φ z .snd P d (λ p → ih p (m p) .snd)
```

<!--en-->
**Lemma** (`separate₀←`{.Agda}) Conversely, a member of the original set that satisfies `φ`{.Agda} is a member of the separated set. Again the statement is a proposition, so `elimProp`{.Agda} applies.
<!--zh-->
**引理** (`separate₀←`{.Agda}) 反过来，原集合中满足 `φ`{.Agda} 的元素是分离所得集合的元素。该陈述同样是命题，所以 `elimProp`{.Agda} 适用。
<!--ja-->
**補題** (`separate₀←`{.Agda}) 逆に、元の集合の要素で `φ`{.Agda} を満たすものは、分離した集合の要素である。この主張も命題なので `elimProp`{.Agda} が使える。
<!--/-->

```agda
  separate₀← : (z v : V♯) → z ∈ᵗ v → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ v
  separate₀← z = elimProp (λ v → isPropΠ2 λ _ _ → isProp∈ᵗ z (separate₀ v)) settCase glueCase
    where
```

<!--en-->
For a presented set, membership of `z`{.Agda} is a sheaf existential of an index `x`{.Agda} with a path from `ix x`{.Agda} to `z`{.Agda}. Given `φ z`{.Agda}, `map♯`{.Agda} turns each such witness into an index of the subtype presentation, transporting the proof of `φ`{.Agda} along the path.
<!--zh-->
对呈现的集合，`z`{.Agda} 属于它，是对指标 `x`{.Agda} 的层化存在量化，其中 `x`{.Agda} 带有从 `ix x`{.Agda} 到 `z`{.Agda} 的路径。给定 `φ z`{.Agda}，`map♯`{.Agda} 把每个这样的见证变成子类型呈现的指标，并沿路径传输 `φ`{.Agda} 的证明。
<!--ja-->
提示された集合では、`z`{.Agda} の帰属は、`ix x`{.Agda} から `z`{.Agda} への経路をもつ添字 `x`{.Agda} の層化存在量化である。`φ z`{.Agda} が与えられれば、`map♯`{.Agda} がそのような各証人を部分型の提示の添字に変え、`φ`{.Agda} の証明を経路に沿って輸送する。
<!--/-->

```agda
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ sett X ix → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (sett X ix)
    settCase X ix _ m q = map♯ (λ u → (u .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (u .snd)) q) , u .snd) m
```

<!--en-->
For a glued set, the claim is pointwise: under each proof `p`{.Agda} it is the induction hypothesis.
<!--zh-->
对粘合集合，断言是逐点的：在每个证明 `p`{.Agda} 之下它就是归纳假设。
<!--ja-->
貼り合わせた集合では、主張は各点ごとであり、各証明 `p`{.Agda} のもとでそれは帰納法の仮定である。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ h p → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (h p))
             → z ∈ᵗ glue P d h → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (glue P d h)
    glueCase P d h ih m q p = ih p (m p) q
```

</div>
</details>

<!--en-->
## Recap

The hierarchy `V♯`{.Agda} is the higher inductive type of presented sets, with equality of presentations stated by the sheaf existential, gluing and separation along irrefutable propositions, and set truncation. It is a sheaf (`isSheafV♯`{.Agda}), its membership `_∈_`{.Agda} is a null proposition, and its equality is null (`nullPath`{.Agda}), so that it carries the structure `𝒮ᵥ`{.Agda}. Eliminating into propositions (`elimProp`{.Agda}) and null propositions (`elimNull`{.Agda}) gives extensionality (`extensionality`{.Agda}), the well-foundedness of membership (`foundationV`{.Agda}), recursion (`∈-rec`{.Agda}) and induction (`∈-induction`{.Agda}) along membership, and irreflexivity (`∈-irrefl`{.Agda}). The bisimulation `_~_`{.Agda}, valued in the small truth values, is equivalent to equality (`≡≃~`{.Agda}), so equality is small (`locallySmall`{.Agda}), and membership is small (`∈-small`{.Agda}). Every set is merely presented (`presented`{.Agda}), and separation by a small condition (`separate₀`{.Agda}) has exactly the expected members (`separate₀→`{.Agda}, `separate₀←`{.Agda}). Thus the hierarchy is a sheaf of sets with small equality and small membership, and none of this uses an assumption beyond the universe level.
<!--zh-->
## 小结

[层级]{.term-ref #hierarchy} `V♯`{.Agda} 是呈现集合的高阶归纳类型：呈现的相等由层化存在量化陈述，另有沿不可反驳命题的粘合与分离，以及集合截断。它是[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，其成员关系 `_∈_`{.Agda} 是零化命题，其相等是零化的 (`nullPath`{.Agda})，所以它带有结构 `𝒮ᵥ`{.Agda}。向命题 (`elimProp`{.Agda}) 与零化命题 (`elimNull`{.Agda}) 的消去给出外延性 (`extensionality`{.Agda})、成员关系的良基性 (`foundationV`{.Agda})、沿成员关系的递归 (`∈-rec`{.Agda}) 与归纳 (`∈-induction`{.Agda})，以及非自反性 (`∈-irrefl`{.Agda})。取值于小真值的互模拟 `_~_`{.Agda} 等价于相等 (`≡≃~`{.Agda})，所以相等是小的 (`locallySmall`{.Agda})，成员关系也是小的 (`∈-small`{.Agda})。每个集合都单纯地呈现 (`presented`{.Agda})，按小条件的分离 (`separate₀`{.Agda}) 恰有预期的元素 (`separate₀→`{.Agda}、`separate₀←`{.Agda})。因此[层级]{.term-ref #hierarchy}是一个[层]{.term-ref #sheaf}，其中集合的相等与成员关系都是小的，这一切除宇宙等级外不用任何假设。
<!--ja-->
## まとめ

階層 `V♯`{.Agda} は提示された集合の高階帰納型であり、提示の等しさは層化存在量化で述べられ、反論不能な命題に沿った貼り合わせと分離、そして集合への切り詰めをもつ。それは層 (`isSheafV♯`{.Agda}) であり、帰属 `_∈_`{.Agda} は零化命題で、等しさは零化的 (`nullPath`{.Agda}) なので、構造 `𝒮ᵥ`{.Agda} をもつ。命題への除去 (`elimProp`{.Agda}) と零化命題への除去 (`elimNull`{.Agda}) が、外延性 (`extensionality`{.Agda})、帰属の整礎性 (`foundationV`{.Agda})、帰属に沿った再帰 (`∈-rec`{.Agda}) と帰納 (`∈-induction`{.Agda})、そして非反射性 (`∈-irrefl`{.Agda}) を与える。小さな真理値に値をとる双模倣 `_~_`{.Agda} は等しさと同値 (`≡≃~`{.Agda}) なので、等しさは小さく (`locallySmall`{.Agda})、帰属も小さい (`∈-small`{.Agda})。すべての集合は単に提示され (`presented`{.Agda})、小さな条件による分離 (`separate₀`{.Agda}) はまさに期待される要素をもつ (`separate₀→`{.Agda}、`separate₀←`{.Agda})。こうして階層は、等しさも帰属も小さい集合の層であり、そのどれもが宇宙レベル以外の仮定を用いない。
<!--/-->
