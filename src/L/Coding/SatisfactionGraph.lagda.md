```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The satisfaction graph
<!--zh-->
# 满足关系的图
<!--ja-->
# 充足関係のグラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
The recursion that defines the satisfaction set of a coded formula lives in the metatheory, so it cannot be named inside a first-order definition over `L`. What can be written in `L` is a binary formula whose witnesses are local data: a candidate table, a set of keys on which it is defined, and the tower of environments it ranges over. This chapter writes that formula, `satGraph`{.Agda}. It relates a key and a set exactly when some candidate table, with a closed domain and the canonical tags and environment tower, satisfies the table specification and records the set at the key. We prove with `graph-in`{.Agda} and `graph-out`{.Agda} that satisfying the formula is equivalent to the sheaf existence of such local data, without yet choosing a table. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
已编码公式的满足集由递归定义，而递归处于元理论之中，因此不能在 `L` 上的一阶定义里直接点名它。能在 `L` 中写出的是一条二元公式，它的见证是局部数据：一张候选表、该表所定义的键集，以及它所涉及的环境塔。本章写出这条公式 `satGraph`{.Agda}。它在恰好存在这样一张候选表时把一个键与一个集合联系起来：该表的定义域封闭，采用规范的标签与环境塔，满足表规格，并在该键处记录该集合。本章用 `graph-in`{.Agda} 与 `graph-out`{.Agda} 证明，满足该公式等价于这种局部数据的层化存在，但此时还不选定任何一张表。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
符号化された論理式の充足集合は再帰で定義され、その再帰はメタ理論の中にあるので、`L` 上の一階の定義の中でそれを直接名指すことはできない。`L` の中で書けるのは、証人が局所データである二項の論理式、すなわち候補の表、その表が定義される鍵の集合、表が関わる環境の塔である。本章はこの論理式 `satGraph`{.Agda} を書き下す。これは、ある候補の表が存在して、その定義域が閉じ、標準的なタグと環境の塔を用い、表の仕様を満たし、その鍵にその集合を記録するときちょうど、鍵と集合を結びつける。`graph-in`{.Agda} と `graph-out`{.Agda} により、この論理式を満たすことがそのような局所データの層化存在と同値であることを証明するが、この段階ではまだ表を選ばない。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SatisfactionGraph {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Coding.Model {ℓ} Ω♯r using ( domAt; appAt; appAt-adequate )
open import L.Coding.Closure {ℓ} Ω♯r using ( closedAt )
open import L.Coding.Expressions {ℓ} Ω♯r using ( i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; sh; nn )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; i12; i13 )
open import L.Coding.EnvironmentTower {ℓ} ds Ω♯r using ( towerAt )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags )
open import L.Coding.SatisfactionClauses {ℓ} Ω♯r using ( tableAt )
```

<!--en-->
Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}, and satisfaction in the constructible universe is `γ ⊨̃ φ`{.Agda}, the shared satisfaction relation imported from `L.Constructible`{.Agda}. Truth values of this logic are null propositions, and `⟨ γ ⊨̃ φ ⟩♯`{.Agda} is the underlying type of one.
<!--zh-->
可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}，可构造宇宙中的满足关系记作 `γ ⊨̃ φ`{.Agda}，即从 `L.Constructible`{.Agda} 导入的共用满足关系。这一逻辑的真值是零化命题，`⟨ γ ⊨̃ φ ⟩♯`{.Agda} 是其中一个的底层类型。
<!--ja-->
構成可能宇宙の要素は、構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda}、構成可能宇宙での充足関係は `γ ⊨̃ φ`{.Agda} と書く。この充足関係は `L.Constructible`{.Agda} から取り込む共有のものである。この論理の真理値は零化命題であり、`⟨ γ ⊨̃ φ ⟩♯`{.Agda} はその基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## The fourteen auxiliary positions

A candidate for the table is described by fourteen auxiliary sets, which the formula binds by fourteen nested existential quantifiers in front of the caller's environment. Four of them have fixed roles. The innermost is the carrier `b`, the set over which environments range. Next come the candidate table `T`, the candidate key set `C` and the tower `E` of environments. The elements of `C` are keys of formulas, whereas the elements of `T` are pairs of a key with a value. Behind these four sit ten tags, one for each formula constructor, and the caller's environment lies behind all of them.
<!--zh-->
## 十四个辅助位置

一张候选表由十四个辅助集合来描述，公式用十四个嵌套的存在量词把它们约束在调用者的环境之前。其中四个有固定的角色。最内层是载体 `b`，即环境所取值的集合；其后依次是候选表 `T`、候选键集 `C` 和环境塔 `E`。`C` 的元素是公式的键，而 `T` 的元素是键与取值配成的对。这四个之后是十个标签，每个公式构造子一个，调用者的环境排在它们全部之后。
<!--ja-->
## 十四個の補助位置

候補の表は十四個の補助的な集合で記述され、論理式は十四個の入れ子の存在量化子で、それらを呼び出し側の環境の前に束縛する。そのうち四つは役割が決まっている。最も内側が台 `b`、すなわち環境が値をとる集合であり、続いて候補の表 `T`、候補の鍵集合 `C`、環境の塔 `E` が並ぶ。`C` の要素は論理式の鍵であり、`T` の要素は鍵と値の対である。この四つの後ろに、論理式の構成子ごとに一つ、計十個のタグが並び、呼び出し側の環境はそのすべての後ろにある。
<!--/-->

<!--en-->
**Construction** (`Bi`{.Agda} `Ti`{.Agda} `Ci`{.Agda} `Ei`{.Agda}) The four structural positions, counted from the innermost binder.

- `Bi`{.Agda} Position 0, the carrier.
- `Ti`{.Agda} Position 1, the candidate table.
- `Ci`{.Agda} Position 2, the candidate key set.
- `Ei`{.Agda} Position 3, the environment tower.
<!--zh-->
**构造** (`Bi`{.Agda} `Ti`{.Agda} `Ci`{.Agda} `Ei`{.Agda}) 四个结构位置，从最内层的约束子数起。

- `Bi`{.Agda} 位置 0，载体。
- `Ti`{.Agda} 位置 1，候选表。
- `Ci`{.Agda} 位置 2，候选键集。
- `Ei`{.Agda} 位置 3，环境塔。
<!--ja-->
**構成** (`Bi`{.Agda} `Ti`{.Agda} `Ci`{.Agda} `Ei`{.Agda}) 四つの構造的な位置。最も内側の束縛子から数える。

- `Bi`{.Agda} 位置 0、台。
- `Ti`{.Agda} 位置 1、候補の表。
- `Ci`{.Agda} 位置 2、候補の鍵集合。
- `Ei`{.Agda} 位置 3、環境の塔。
<!--/-->

```agda
Bi Ti Ci Ei : ∀ {n} → Fin (14 + n)
Bi = i0
Ti = i1
Ci = i2
Ei = i3
```

<!--en-->
**Construction** (`NN`{.Agda}) The tag of the constructor with index `k`{.Agda} sits at position four plus its index. The map `NN`{.Agda} sends the ten indices to the positions `i4`{.Agda} through `i13`{.Agda}, and every clause of the table specification finds its tag through this one map. The indices follow the clauses of `tableAt`{.Agda}, and the first two belong to the atomic formulas, membership and equality.
<!--zh-->
**构造** (`NN`{.Agda}) 下标为 `k`{.Agda} 的构造子的标签位于位置 4 加上 `k`{.Agda} 所得的位置。映射 `NN`{.Agda} 把十个下标送到位置 `i4`{.Agda} 至 `i13`{.Agda}，表规格的每条子句都通过这一个映射找到自己的标签。下标的次序与 `tableAt`{.Agda} 的子句一致，前两个属于原子公式，即成员关系与相等。
<!--ja-->
**構成** (`NN`{.Agda}) 添字 `k`{.Agda} の構成子のタグは位置 4 に `k`{.Agda} を足した位置にある。写像 `NN`{.Agda} は十個の添字を位置 `i4`{.Agda} から `i13`{.Agda} へ送り、表の仕様のすべての節はこの一つの写像を通して自分のタグを見つける。添字の順は `tableAt`{.Agda} の節の順に従い、最初の二つは原子論理式、すなわち所属と等号に属する。
<!--/-->

```agda
NN : ∀ {n} → Fin 10 → Fin (14 + n)
NN zero = i4
NN (suc zero) = i5
```

<!--en-->
The indices two to four belong to the binary connectives `_∧̇_`{.Agda}, [_∨̇_](FOL.Syntax.html#Formula._∨̇_){.Agda} and [_⇒̇_](FOL.Syntax.html#Formula._⇒̇_){.Agda}.
<!--zh-->
下标二至四属于二元联结词 `_∧̇_`{.Agda}、[_∨̇_](FOL.Syntax.html#Formula._∨̇_){.Agda} 与 [_⇒̇_](FOL.Syntax.html#Formula._⇒̇_){.Agda}。
<!--ja-->
添字二から四は二項結合子 `_∧̇_`{.Agda}、[_∨̇_](FOL.Syntax.html#Formula._∨̇_){.Agda}、[_⇒̇_](FOL.Syntax.html#Formula._⇒̇_){.Agda} に属する。
<!--/-->

```agda
NN (suc (suc zero)) = i6
NN (suc (suc (suc zero))) = i7
NN (suc (suc (suc (suc zero)))) = i8
```

<!--en-->
The last five indices belong to falsity, the two unbounded quantifiers and the two quantifiers bounded by a term. The tag of the last constructor sits at `i13`{.Agda}, so it is bound by the outermost of the fourteen quantifiers.
<!--zh-->
最后五个下标属于假、两个无界量词，以及两个由词项界定的量词。最后一个构造子的标签位于 `i13`{.Agda}，所以它由十四个量词中最外层的那个约束。
<!--ja-->
最後の五つの添字は、偽、二つの無界量化子、項で限られた二つの量化子に属する。最後の構成子のタグは `i13`{.Agda} にあるので、十四個の量化子のうち最も外側のものに束縛される。
<!--/-->

```agda
NN (suc (suc (suc (suc (suc zero))))) = i9
NN (suc (suc (suc (suc (suc (suc zero)))))) = i10
NN (suc (suc (suc (suc (suc (suc (suc zero))))))) = i11
NN (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = i12
NN (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = i13
```

<!--en-->
**Construction** (`sh14`{.Agda}) The caller's own positions, for the key and for the value, move by fourteen places once the binders are in front of them.
<!--zh-->
**构造** (`sh14`{.Agda}) 约束子排到调用者自己的位置之前后，键与取值所在的位置要整体后移十四位。
<!--ja-->
**構成** (`sh14`{.Agda}) 束縛子が前に並ぶと、呼び出し側自身の位置、すなわち鍵と値の位置は十四だけずれる。
<!--/-->

```agda
sh14 : ∀ {n} → Fin n → Fin (14 + n)
sh14 i = sh 14 i
```

<!--en-->
**Construction** (`ev`{.Agda}) The function `ev`{.Agda} is the semantic counterpart of this layout. Given tags `ν`{.Agda}, sets `E`{.Agda}, `C`{.Agda}, `T`{.Agda}, `b`{.Agda} and the caller's environment `γ`{.Agda}, it lists the environment in which the fourteen quantifiers have been instantiated. Position `NN k`{.Agda} of this environment holds `ν k`{.Agda}.
<!--zh-->
**构造** (`ev`{.Agda}) 函数 `ev`{.Agda} 是这一布局在语义上的对应物。给定标签 `ν`{.Agda}、集合 `E`{.Agda}、`C`{.Agda}、`T`{.Agda}、`b`{.Agda} 以及调用者的环境 `γ`{.Agda}，它列出十四个量词被实例化之后的环境。该环境的位置 `NN k`{.Agda} 保存 `ν k`{.Agda}。
<!--ja-->
**構成** (`ev`{.Agda}) 関数 `ev`{.Agda} は、この配置の意味論的な対応物である。タグ `ν`{.Agda}、集合 `E`{.Agda}、`C`{.Agda}、`T`{.Agda}、`b`{.Agda}、呼び出し側の環境 `γ`{.Agda} が与えられると、十四個の量化子が具体化された後の環境を並べる。この環境の位置 `NN k`{.Agda} は `ν k`{.Agda} を保持する。
<!--/-->

```agda
ev : ∀ {n} → (Fin 10 → S) → S → S → S → S → Vec S n → Vec S (14 + n)
ev ν E C T b γ =
  b ∷ T ∷ C ∷ E ∷ ν f0 ∷ ν f1 ∷ ν f2 ∷ ν f3 ∷ ν f4 ∷ ν f5
    ∷ ν f6 ∷ ν f7 ∷ ν f8 ∷ ν f9 ∷ γ
```

<!--en-->
## Calibrating the constructor tags

The ten clauses of the table specification need to know which numeral marks which constructor. The tags are bound by quantifiers, so nothing yet says that they are the numerals 0 to 9. The statement `Tags γ N`{.Agda} says it for an environment `γ`{.Agda} and a position map `N`{.Agda}: position `N k`{.Agda} holds the standard numeral for `toℕ k`{.Agda}. This section gives a canonical assignment of tags, an object-language formula that forces the same calibration, and the two readings between the formula and `Tags`{.Agda}.
<!--zh-->
## 校准构造子标签

表规格的十条子句需要知道哪个数码标记哪个构造子。标签由量词约束，所以目前没有任何东西说明它们就是数码 0 到 9。陈述 `Tags γ N`{.Agda} 对环境 `γ`{.Agda} 和位置映射 `N`{.Agda} 说出这一点：位置 `N k`{.Agda} 保存 `toℕ k`{.Agda} 对应的标准数码。本节给出一个规范的标签指派、一条在对象语言中强制同一校准的公式，以及这条公式与 `Tags`{.Agda} 之间的两个读法。
<!--ja-->
## 構成子のタグの校正

表の仕様の十個の節は、どの数項がどの構成子を表すかを知る必要がある。タグは量化子で束縛されるので、それらが数項 0 から 9 であることはまだ何も保証されていない。主張 `Tags γ N`{.Agda} は、環境 `γ`{.Agda} と位置の写像 `N`{.Agda} についてそれを述べる。位置 `N k`{.Agda} が `toℕ k`{.Agda} に対応する標準的な数項を保持する、という主張である。本節では、標準的なタグの割当て、同じ校正を強制する対象言語の論理式、そしてこの論理式と `Tags`{.Agda} の間の二つの読解を与える。
<!--/-->

<!--en-->
**Construction** (`numν`{.Agda}) The canonical assignment sends the index `k`{.Agda} to the numeral `nn (toℕ k)`{.Agda}, a numeral together with the proof that it is constructible.
<!--zh-->
**构造** (`numν`{.Agda}) 规范指派把下标 `k`{.Agda} 送到数码 `nn (toℕ k)`{.Agda}，即一个数码连同它可构造的证明。
<!--ja-->
**構成** (`numν`{.Agda}) 標準的な割当ては、添字 `k`{.Agda} を数項 `nn (toℕ k)`{.Agda}、すなわち構成可能であることの証明を伴う数項へ送る。
<!--/-->

```agda
numν : Fin 10 → S
numν k = nn (toℕ k)
```

<!--en-->
**Lemma** (`numTags`{.Agda}) The canonical assignment satisfies `Tags`{.Agda}, whatever the other sets of the frame are.
<!--zh-->
**引理** (`numTags`{.Agda}) 无论框架中的其他集合是什么，规范指派都满足 `Tags`{.Agda}。
<!--ja-->
**補題** (`numTags`{.Agda}) 標準的な割当ては、フレームの他の集合が何であっても `Tags`{.Agda} を満たす。
<!--/-->

```agda
numTags : ∀ {n} (E C T b : S) (γ : Vec S n) → Tags (ev numν E C T b γ) NN
```

<!--en-->
**Proof** Position `NN k`{.Agda} of `ev numν E C T b γ`{.Agda} holds `numν k`{.Agda}, whose underlying set is the numeral for `toℕ k`{.Agda} by the definition of `nn`{.Agda}. Every equation therefore holds by `refl`{.Agda}.
<!--zh-->
**证明** `ev numν E C T b γ`{.Agda} 的位置 `NN k`{.Agda} 保存 `numν k`{.Agda}，按 `nn`{.Agda} 的定义，它的[底层]{.gloss}集合就是 `toℕ k`{.Agda} 对应的数码。因此每个等式都由 `refl`{.Agda} 得到。
<!--ja-->
**証明** `ev numν E C T b γ`{.Agda} の位置 `NN k`{.Agda} は `numν k`{.Agda} を保持し、`nn`{.Agda} の定義により、その基礎となる集合は `toℕ k`{.Agda} に対応する数項である。したがってどの等式も `refl`{.Agda} で成り立つ。
<!--/-->

```agda
numTags E C T b γ zero = refl
numTags E C T b γ (suc zero) = refl
numTags E C T b γ (suc (suc zero)) = refl
numTags E C T b γ (suc (suc (suc zero))) = refl
numTags E C T b γ (suc (suc (suc (suc zero)))) = refl
```

<!--en-->
The ten clauses differ only in the index pattern. Agda needs to see the pattern, because `NN`{.Agda} is itself defined by cases and does not compute at a variable index.
<!--zh-->
十条子句只在下标的模式上不同。Agda 需要看到这一模式，因为 `NN`{.Agda} 本身按情形定义，在变量下标处不会计算。
<!--ja-->
十個の節は添字のパターンだけが異なる。Agda がそのパターンを見る必要があるのは、`NN`{.Agda} 自体が場合分けで定義されていて、変数の添字では計算が進まないからである。
<!--/-->

```agda
numTags E C T b γ (suc (suc (suc (suc (suc zero))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc zero)))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = refl
numTags E C T b γ (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = refl
```

<!--en-->
**Definition** (`numsAt`{.Agda}) The object-language form of the calibration is a conjunction of ten equations. The conjunction is nested to the right, and each equation identifies one tag position with the constant naming its numeral.
<!--zh-->
**定义** (`numsAt`{.Agda}) 校准在对象语言中的形式是十个等式的合取。合取向右嵌套，每个等式把一个标签位置与指称其数码的常元认同。
<!--ja-->
**定義** (`numsAt`{.Agda}) 校正の対象言語での形は、十個の等式の連言である。連言は右に入れ子になり、各等式は一つのタグの位置を、その数項を名指す定数と同一視する。
<!--/-->

```agda
numsAt : ∀ {n} → Formula S (14 + n)
```

<!--en-->
The formula needs no environment of its own beyond the frame, because the constants `nn 0`{.Agda} to `nn 9`{.Agda} are numerals fixed once and for all.
<!--zh-->
这条公式除框架之外不需要自己的环境，因为常元 `nn 0`{.Agda} 到 `nn 9`{.Agda} 是一次性固定的数码。
<!--ja-->
この論理式はフレームのほかに自分の環境を必要としない。定数 `nn 0`{.Agda} から `nn 9`{.Agda} は、一度だけ固定された数項だからである。
<!--/-->

```agda
numsAt =
  (var i4 ≐ con (nn 0)) ∧̇ ((var i5 ≐ con (nn 1)) ∧̇ ((var i6 ≐ con (nn 2)) ∧̇
  ((var i7 ≐ con (nn 3)) ∧̇ ((var i8 ≐ con (nn 4)) ∧̇ ((var i9 ≐ con (nn 5)) ∧̇
  ((var i10 ≐ con (nn 6)) ∧̇ ((var i11 ≐ con (nn 7)) ∧̇
  ((var i12 ≐ con (nn 8)) ∧̇ (var i13 ≐ con (nn 9))))))))))
```

<!--en-->
**Lemma** (`nums-out`{.Agda}) A satisfaction of `numsAt`{.Agda} gives the host-level calibration `Tags`{.Agda}.
<!--zh-->
**引理** (`nums-out`{.Agda}) `numsAt`{.Agda} 的满足给出宿主一侧的校准 `Tags`{.Agda}。
<!--ja-->
**補題** (`nums-out`{.Agda}) `numsAt`{.Agda} の充足は、ホスト側の校正 `Tags`{.Agda} を与える。
<!--/-->

```agda
nums-out : ∀ {n} (ν : Fin 10 → S) (E C T b : S) (γ : Vec S n)
         → ⟨ ev ν E C T b γ ⊨̃ numsAt ⟩♯ → Tags (ev ν E C T b γ) NN
```

<!--en-->
**Proof** A satisfaction of the right-nested conjunction is a nested pair. For the index `k`{.Agda} we take `k`{.Agda} second projections and then the first projection. This is the elimination of a conjunction, and it neither chooses a tag nor shows that the tags are unique.
<!--zh-->
**证明** 向右嵌套的合取的满足是一个嵌套的对。对下标 `k`{.Agda}，取 `k`{.Agda} 次第二投影再取第一投影。这只是合取的消去，既不选取标签，也不表明标签唯一。
<!--ja-->
**証明** 右に入れ子になった連言の充足は、入れ子の対である。添字 `k`{.Agda} については、第二射影を `k`{.Agda} 回とり、その後に第一射影をとる。これは連言の除去であり、タグを選ぶことも、タグが一意であることを示すこともない。
<!--/-->

```agda
nums-out ν E C T b γ h zero = h .fst
nums-out ν E C T b γ h (suc zero) = h .snd .fst
nums-out ν E C T b γ h (suc (suc zero)) = h .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc zero))) = h .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc zero)))) = h .snd .snd .snd .snd .fst
```

<!--en-->
The same pattern continues for the last five indices, with one exception at the end. The final conjunct of `numsAt`{.Agda} is not followed by another conjunction, so at the last index the remaining component is already the final equation and no first projection follows.
<!--zh-->
最后五个下标沿用同样的模式，只在末尾有一个例外。`numsAt`{.Agda} 的最后一个合取项后面不再有合取，所以在最后一个下标处，剩下的分量已经是最后一个等式，不再取第一投影。
<!--ja-->
最後の五つの添字でも同じパターンが続くが、最後に一つだけ例外がある。`numsAt`{.Agda} の最後の連言肢の後にはもう連言がないので、最後の添字では残った成分がすでに最後の等式であり、第一射影は続かない。
<!--/-->

```agda
nums-out ν E C T b γ h (suc (suc (suc (suc (suc zero))))) = h .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc zero)))))) = h .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc zero))))))) = h .snd .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = h .snd .snd .snd .snd .snd .snd .snd .snd .fst
nums-out ν E C T b γ h (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = h .snd .snd .snd .snd .snd .snd .snd .snd .snd
```

<!--en-->
**Lemma** (`nums-in`{.Agda}) Conversely, the calibration `Tags`{.Agda} gives a satisfaction of `numsAt`{.Agda}.
<!--zh-->
**引理** (`nums-in`{.Agda}) 反过来，校准 `Tags`{.Agda} 给出 `numsAt`{.Agda} 的满足。
<!--ja-->
**補題** (`nums-in`{.Agda}) 逆に、校正 `Tags`{.Agda} は `numsAt`{.Agda} の充足を与える。
<!--/-->

```agda
nums-in : ∀ {n} (ν : Fin 10 → S) (E C T b : S) (γ : Vec S n)
        → Tags (ev ν E C T b γ) NN → ⟨ ev ν E C T b γ ⊨̃ numsAt ⟩♯
```

<!--en-->
**Proof** The ten equations of `Tags`{.Agda} at the ten indices are placed into the nested pair in the order of the conjunction.
<!--zh-->
**证明** `Tags`{.Agda} 在十个下标处的十个等式，按合取的顺序放入嵌套的对中。
<!--ja-->
**証明** `Tags`{.Agda} の十個の下標での十個の等式を、連言の順に入れ子の対へ並べる。
<!--/-->

```agda
nums-in ν E C T b γ tg =
    tg f0 , (tg f1 , (tg f2 , (tg f3 , (tg f4 , (tg f5
  , (tg f6 , (tg f7 , (tg f8 , tg f9))))))))
```

<!--en-->
## The graph formula

We can now assemble the frame. The formula takes a formula `pin`{.Agda} over the fourteen extended positions, together with the caller's positions `x`{.Agda} for the key and `y`{.Agda} for the value. The formula `pin`{.Agda} says how the bound carrier is related to the outside, and it is the only place where the instances below differ.
<!--zh-->
## 图公式

现在可以装配框架了。该公式接受一条位于十四个扩展位置之上的公式 `pin`{.Agda}，以及调用者的位置 `x`{.Agda} (键) 与 `y`{.Agda} (取值)。公式 `pin`{.Agda} 说明被约束的载体与外部如何关联，下面各个实例只在这一处不同。
<!--ja-->
## グラフの論理式

これでフレームを組み立てられる。論理式は、十四個の拡張された位置の上の論理式 `pin`{.Agda} と、呼び出し側の鍵の位置 `x`{.Agda}、値の位置 `y`{.Agda} をとる。論理式 `pin`{.Agda} は、束縛された台が外側とどう関係するかを述べ、以下の実例が異なるのはこの一点だけである。
<!--/-->

<!--en-->
**Construction** (`satGraphOn`{.Agda}) Fourteen existential quantifiers bind the frame, and their body is the conjunction of the following conditions, in this order.

- `pin`{.Agda} The relation of the bound carrier to the outside.
- `numsAt`{.Agda} The tags are the standard numerals.
- `towerAt Ei Bi (NN f0)`{.Agda} The set at `Ei`{.Agda} is the environment tower over the carrier at `Bi`{.Agda}, with the numeral zero at the first tag position.
- `closedAt Ci`{.Agda} The key set contains, for each of its keys, the keys of the immediate subformulas that the constructor demands.
- `domAt Ti Ci`{.Agda} The keys of the table are exactly the elements of the key set.
- `appAt Ti (sh14 x) (sh14 y)`{.Agda} The pair of the caller's key and value is an entry of the table.
- `tableAt Ti Bi Ci Ei NN`{.Agda} The table obeys the ten clauses of satisfaction.
<!--zh-->
**构造** (`satGraphOn`{.Agda}) 十四个存在量词约束框架，它们的主体是下列条件按此顺序的合取。

- `pin`{.Agda} 被约束的载体与外部的关系。
- `numsAt`{.Agda} 标签就是标准数码。
- `towerAt Ei Bi (NN f0)`{.Agda} `Ei`{.Agda} 处的集合是 `Bi`{.Agda} 处载体上的环境塔，数码零位于第一个标签位置。
- `closedAt Ci`{.Agda} 键集对其中每个键，包含该构造子所要求的直接子公式的键。
- `domAt Ti Ci`{.Agda} 表的键恰是键集的元素。
- `appAt Ti (sh14 x) (sh14 y)`{.Agda} 调用者的键与取值所成的对是表的一项。
- `tableAt Ti Bi Ci Ei NN`{.Agda} 表服从满足关系的十条子句。
<!--ja-->
**構成** (`satGraphOn`{.Agda}) 十四個の存在量化子がフレームを束縛し、その本体は次の条件をこの順に連言でつないだものである。

- `pin`{.Agda} 束縛された台と外側の関係。
- `numsAt`{.Agda} タグは標準的な数項である。
- `towerAt Ei Bi (NN f0)`{.Agda} `Ei`{.Agda} の集合は `Bi`{.Agda} の台の上の環境の塔であり、数項の零が最初のタグの位置にある。
- `closedAt Ci`{.Agda} 鍵集合は、各鍵について、その構成子が要求する直接の部分式の鍵を含む。
- `domAt Ti Ci`{.Agda} 表の鍵は、鍵集合の要素にちょうど一致する。
- `appAt Ti (sh14 x) (sh14 y)`{.Agda} 呼び出し側の鍵と値の対は、表の項目である。
- `tableAt Ti Bi Ci Ei NN`{.Agda} 表は充足関係の十個の節に従う。
<!--/-->

```agda
private
  opaque
    satGraphOn : ∀ {n} → Formula S (14 + n)
               → Fin n → Fin n → Formula S n
```

<!--en-->
The table and the key set are bound, not named, so a value is justified by any admissible table: the formula asserts that some admissible table records the pair. The construction is opaque, so satisfying it at a concrete environment does not evaluate its body; only the two lemmas of the next section unfold it.
<!--zh-->
表与键集是被约束的，而不是被点名的，所以一个取值可以由任何合格的表来证成：该公式断言某张合格的表记录了这个对。这个构造是不透明的，所以在具体环境中满足它时不会求值其主体；只有下一节的两个引理展开它。
<!--ja-->
表と鍵集合は名指されるのではなく束縛されるので、値は任意の条件を満たす表で正当化される。論理式が主張するのは、条件を満たすある表がその対を記録することである。この構成は不透明なので、具体的な環境で充足するときに本体は評価されない。それを展開するのは次の節の二つの補題だけである。
<!--/-->

```agda
    satGraphOn pin x y =
      ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (( pin
        ∧̇ ( numsAt
```

<!--en-->
The first two conjuncts calibrate the frame: `pin`{.Agda} ties the bound carrier to the outside, and `numsAt`{.Agda} fixes the tags. The remaining five describe the candidate itself: its environment tower, its key set, the domain of the table, the caller's pair, and the ten clauses.
<!--zh-->
前两个合取项校准框架：`pin`{.Agda} 把被约束的载体与外部联系起来，`numsAt`{.Agda} 固定标签。其余五个描述候选者本身：它的环境塔、键集、表的定义域、调用者的对，以及十条子句。
<!--ja-->
最初の二つの連言肢はフレームを校正する。`pin`{.Agda} は束縛された台を外側と結びつけ、`numsAt`{.Agda} はタグを固定する。残りの五つは候補そのものを記述する。環境の塔、鍵集合、表の定義域、呼び出し側の対、そして十個の節である。
<!--/-->

```agda
        ∧̇ ( towerAt Ei Bi (NN f0)
        ∧̇ ( closedAt Ci
        ∧̇ ( domAt Ti Ci
        ∧̇ ( appAt Ti (sh14 x) (sh14 y)
        ∧̇ tableAt Ti Bi Ci Ei NN ))))))))))))))))))))
```

<!--en-->
**Definition** (`GraphWitOn`{.Agda}) The host-level witness type flattens the same information. A witness consists of the tags `ν`{.Agda} and the sets `E`{.Agda}, `C`{.Agda}, `T`{.Agda}, `b`{.Agda}, followed by seven certificates: the carrier `b`{.Agda} has the same underlying set as the reference `W`{.Agda}; the tags are calibrated; the tower, closure and domain formulas hold at the assembled environment; the pair of the key and the value belongs to the underlying set of `T`{.Agda}; and `tableAt`{.Agda} holds. The entry is an ordinary membership here, whereas the formula uses the application reader `appAt`{.Agda}. The two domain certificates serve different purposes: `domAt`{.Agda} lets a consumer conclude that a queried key lies in `C`{.Agda}, and the totality inside `tableAt`{.Agda} supplies values for subkeys.
<!--zh-->
**定义** (`GraphWitOn`{.Agda}) 宿主一侧的见证类型把同样的信息摊平。一个见证由标签 `ν`{.Agda} 与集合 `E`{.Agda}、`C`{.Agda}、`T`{.Agda}、`b`{.Agda} 组成，后跟七项证书：载体 `b`{.Agda} 与参照集合 `W`{.Agda} 有相同的[底层]{.gloss}集合；标签已校准；塔、封闭性和定义域的公式在装配出的环境中成立；键与取值所成的对属于 `T`{.Agda} 的[底层]{.gloss}集合；以及 `tableAt`{.Agda} 成立。这里的条目是普通的成员关系，而公式使用的是应用读式 `appAt`{.Agda}。两个定义域证书用途不同：`domAt`{.Agda} 让使用者得出被查询的键属于 `C`{.Agda}，而 `tableAt`{.Agda} 内部的完全性则为子键提供取值。
<!--ja-->
**定義** (`GraphWitOn`{.Agda}) ホスト側の証人の型は、同じ情報を平らに並べる。証人は、タグ `ν`{.Agda} と集合 `E`{.Agda}、`C`{.Agda}、`T`{.Agda}、`b`{.Agda}、それに続く七つの証明書からなる。台 `b`{.Agda} は参照 `W`{.Agda} と基礎となる集合が等しい。タグは校正されている。塔、閉性、定義域の論理式は組み立てた環境で成り立つ。鍵と値の対は `T`{.Agda} の基礎となる集合に属する。そして `tableAt`{.Agda} が成り立つ。ここで項目は通常の帰属であり、論理式は適用の読解式 `appAt`{.Agda} を用いる。二つの定義域の証明書は用途が異なる。`domAt`{.Agda} は、問い合わせた鍵が `C`{.Agda} に属すると使う側に結論させ、`tableAt`{.Agda} の内部の全域性は、部分鍵に値を与える。
<!--/-->

```agda
private
  GraphWitOn : ∀ {n} → S → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
  GraphWitOn W x y γ =
    Σ[ ν ∶ (Fin 10 → S) ] (Σ[ E ∶ S ] (Σ[ C ∶ S ] (Σ[ T ∶ S ] (Σ[ b ∶ S ] ((b .fst ≡ W .fst) × (Tags (ev ν E C T b γ) NN × (⟨ (ev ν E C T b γ) ⊨̃ towerAt Ei Bi (NN f0) ⟩♯ × (⟨ (ev ν E C T b γ) ⊨̃ closedAt Ci ⟩♯ × (⟨ (ev ν E C T b γ) ⊨̃ domAt Ti Ci ⟩♯ × (pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ᵗ T .fst × ⟨ (ev ν E C T b γ) ⊨̃ tableAt Ti Bi Ci Ei NN ⟩♯))))))))))
```

<!--en-->
## Passing between the formula and its witnesses

Satisfying `satGraphOn`{.Agda} and having a witness are logically equivalent, once the carrier condition is read correctly. The two readings are proved together for an arbitrary `pin`{.Agda}, with the reference set `W`{.Agda}, the query positions and the outer environment fixed. All fields of the witness except the carrier equation already have a fixed interpretation among the conjuncts, so the only extra hypothesis is a reading `rd`{.Agda} of the carrier condition. Both directions live inside the sheaf existential: neither produces a witness, they only transport the fact that one exists.
<!--zh-->
## 在公式与见证之间往返

一旦正确读取载体条件，满足 `satGraphOn`{.Agda} 与拥有见证在逻辑上等价。这两个读法对任意的 `pin`{.Agda} 一并证明，其中参照集合 `W`{.Agda}、查询位置与外层环境都是固定的。除载体等式之外，见证的所有字段在各合取支中都已有确定的解释，所以唯一额外的假设就是对载体条件的读法 `rd`{.Agda}。两个方向都在层化存在量化之内进行：它们都不产生见证，只传递见证存在这一事实。
<!--ja-->
## 論理式と証人の間の往復

台の条件を正しく読めば、`satGraphOn`{.Agda} を満たすことと証人をもつことは論理的に同値である。二つの読解は、任意の `pin`{.Agda} について、参照の集合 `W`{.Agda}、問い合わせの位置、外側の環境を固定して一緒に証明する。台の等式を除く証人のすべての成分は、連言の各項ですでに解釈が定まっているので、追加で必要な仮定は台の条件の読み方 `rd`{.Agda} だけである。どちらの向きも層化存在量化の内部で行われ、証人を作り出すことはなく、証人が存在するという事実を運ぶだけである。
<!--/-->

<!--en-->
The theorems sit in a submodule that fixes the carrier condition `pin`{.Agda}, the reference `W`{.Agda}, the positions `x`{.Agda} and `y`{.Agda}, and the environment `γ`{.Agda}.
<!--zh-->
下面的定理位于一个子模块中，该子模块固定载体条件 `pin`{.Agda}、参照 `W`{.Agda}、位置 `x`{.Agda} 与 `y`{.Agda}，以及环境 `γ`{.Agda}。
<!--ja-->
以下の定理は、台の条件 `pin`{.Agda}、参照 `W`{.Agda}、位置 `x`{.Agda} と `y`{.Agda}、環境 `γ`{.Agda} を固定する部分モジュールの中にある。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (pin : Formula S (14 + n)) (W : S)
           (x y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The two lemmas below unfold the opaque definition of `satGraphOn`{.Agda}.
<!--zh-->
下面两个引理展开 `satGraphOn`{.Agda} 的不透明定义。
<!--ja-->
以下の二つの補題は `satGraphOn`{.Agda} の不透明な定義を展開する。
<!--/-->

```agda
    opaque
      unfolding satGraphOn
```

<!--en-->
**Lemma** (`graphOn-in`{.Agda}) Suppose that `rd`{.Agda} reads the carrier condition: for any tags and sets whose carrier agrees with `W`{.Agda}, the condition `pin`{.Agda} holds at the assembled environment. Then a witness, under the sheaf existential, gives a satisfaction of `satGraphOn pin x y`{.Agda}.
<!--zh-->
**引理** (`graphOn-in`{.Agda}) 设 `rd`{.Agda} 读取载体条件：对任意标签与集合，只要其载体与 `W`{.Agda} 一致，条件 `pin`{.Agda} 就在装配出的环境中成立。那么层化存在量化之下的见证给出 `satGraphOn pin x y`{.Agda} 的满足。
<!--ja-->
**補題** (`graphOn-in`{.Agda}) `rd`{.Agda} が台の条件を読むとする。すなわち、台が `W`{.Agda} と一致する任意のタグと集合について、条件 `pin`{.Agda} は組み立てた環境で成り立つ。このとき、層化存在量化の下の証人は `satGraphOn pin x y`{.Agda} の充足を与える。
<!--/-->

```agda
      graphOn-in : ((ν : Fin 10 → S) (E C T b : S) → b .fst ≡ W .fst
                     → ⟨ ev ν E C T b γ ⊨̃ pin ⟩♯)
                 → ∥ GraphWitOn W x y γ ∥♯[ ℓ ] → ⟨ γ ⊨̃ satGraphOn pin x y ⟩♯
```

<!--en-->
**Proof** The hypothesis and the conclusion are both sheaf existentials, so the whole argument is a `map♯`{.Agda}: it sends a flat witness, component by component, to the fourteen-level witness that the formula demands.
<!--zh-->
**证明** 假设与结论都是层化存在量化，所以整个论证是一次 `map♯`{.Agda}：它把摊平的见证逐分量送到公式所要求的十四重见证。
<!--ja-->
**証明** 仮定も結論も層化存在量化なので、議論全体は一回の `map♯`{.Agda} である。それは、平らな証人を成分ごとに、論理式が要求する十四段の証人へ送る。
<!--/-->

```agda
      graphOn-in rd = map♯
        (λ { (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) →
```

<!--en-->
The existentials are re-nested in the order of the layout. The outermost one receives the tag of the tenth constructor, then come the other nine tags, then `E`{.Agda}, `C`{.Agda}, `T`{.Agda}, and the innermost receives `b`{.Agda}.
<!--zh-->
存在量词按布局的顺序重新嵌套：最外层接收第十个构造子的标签，然后是另外九个标签，再是 `E`{.Agda}、`C`{.Agda}、`T`{.Agda}，最内层接收 `b`{.Agda}。
<!--ja-->
存在量化子は配置の順に入れ子にし直す。最も外側は十番目の構成子のタグを受け取り、次に残りの九個のタグ、そして `E`{.Agda}、`C`{.Agda}、`T`{.Agda} が続き、最も内側が `b`{.Agda} を受け取る。
<!--/-->

```agda
            ν f9
          , ∣ ν f8 , ∣ ν f7 , ∣ ν f6 , ∣ ν f5 , ∣ ν f4
          , ∣ ν f3 , ∣ ν f2 , ∣ ν f1 , ∣ ν f0 , ∣ E , ∣ C , ∣ T , ∣ b
```

<!--en-->
The carrier condition is supplied by `rd`{.Agda}, and the calibration is converted by `nums-in`{.Agda}.
<!--zh-->
载体条件由 `rd`{.Agda} 提供，校准由 `nums-in`{.Agda} 转换。
<!--ja-->
台の条件は `rd`{.Agda} が与え、校正は `nums-in`{.Agda} で変換する。
<!--/-->

```agda
          , ( rd ν E C T b eb
            , ( nums-in ν E C T b γ tg
```

<!--en-->
The tower, closure and domain certificates pass through unchanged, since they are satisfactions at the very environment that the frame assembles.
<!--zh-->
塔、封闭性和定义域的证书原样通过，因为它们正是框架所装配的那个环境中的满足。
<!--ja-->
塔、閉性、定義域の証明書は、フレームが組み立てるまさにその環境での充足なので、そのまま通る。
<!--/-->

```agda
            , ( hE
            , ( hc
            , ( hd
```

<!--en-->
The entry of the table is the one component that changes language: `appAt-adequate`{.Agda} identifies the satisfaction of the application reader with the membership of the pair in `T`{.Agda}, and we transport along it. The thirteen inner existentials are introduced by `∣_∣♯`{.Agda}.
<!--zh-->
条目是唯一需要换语言的分量：`appAt-adequate`{.Agda} 把应用读式的满足等同于该对属于 `T`{.Agda}，我们沿它传输。内部的十三个存在量词由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
表の項目は言語を変える唯一の成分であり、`appAt-adequate`{.Agda} が適用の読解式の充足を、対が `T`{.Agda} に属することと同一視するので、それに沿って輸送する。内側の十三個の存在量化子は `∣_∣♯`{.Agda} で導入する。
<!--/-->

```agda
            , ( subst ⟨_⟩♯
                  (sym (appAt-adequate Ti (sh14 x) (sh14 y) (ev ν E C T b γ))) ha
              , h12 ))))))
            ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ })
```

<!--en-->
**Lemma** (`graphOn-out`{.Agda}) Conversely, suppose that `rd`{.Agda} reads the carrier condition backwards: whenever `pin`{.Agda} holds at an assembled environment, the carrier agrees with `W`{.Agda}. Then a satisfaction of `satGraphOn pin x y`{.Agda} gives a witness under the sheaf existential.
<!--zh-->
**引理** (`graphOn-out`{.Agda}) 反过来，设 `rd`{.Agda} 反向读取载体条件：只要 `pin`{.Agda} 在某个装配出的环境中成立，该载体就与 `W`{.Agda} 一致。那么 `satGraphOn pin x y`{.Agda} 的满足在层化存在量化之下给出一个见证。
<!--ja-->
**補題** (`graphOn-out`{.Agda}) 逆に、`rd`{.Agda} が台の条件を逆向きに読むとする。すなわち、`pin`{.Agda} が組み立てた環境で成り立つなら、その台は `W`{.Agda} と一致する。このとき、`satGraphOn pin x y`{.Agda} の充足は、層化存在量化の下で証人を与える。
<!--/-->

```agda
      graphOn-out : ((ν : Fin 10 → S) (E C T b : S)
                      → ⟨ ev ν E C T b γ ⊨̃ pin ⟩♯ → b .fst ≡ W .fst)
                  → ⟨ γ ⊨̃ satGraphOn pin x y ⟩♯ → ∥ GraphWitOn W x y γ ∥♯[ ℓ ]
```

<!--en-->
**Proof** The input is a satisfaction of fourteen nested existentials, and the target is again a sheaf existential. Eliminating an existential into a sheaf existential is legitimate, so `bind♯`{.Agda} opens the layers one at a time. The first five layers recover the tags `n9`{.Agda} to `n5`{.Agda}, of the quantifiers and of falsity, from the outside in.
<!--zh-->
**证明** 输入是十四个嵌套存在量词的满足，目标则仍是层化存在量化。把存在量词消去到层化存在量化中是合法的，所以 `bind♯`{.Agda} 逐重打开。前五重由外向内取回量词与假的标签 `n9`{.Agda} 至 `n5`{.Agda}。
<!--ja-->
**証明** 入力は十四個の入れ子の存在量化子の充足であり、目標はやはり層化存在量化である。存在量化子を層化存在量化の中へ除去するのは正当なので、`bind♯`{.Agda} が一重ずつ開く。最初の五段は、外側から順に、量化子と偽のタグ `n9`{.Agda} から `n5`{.Agda} を取り出す。
<!--/-->

```agda
      graphOn-out rd h = bind♯ h (λ { (n9 , h9) →
        bind♯ h9 (λ { (n8 , h8) →
        bind♯ h8 (λ { (n7 , h7) →
        bind♯ h7 (λ { (n6 , h6) →
        bind♯ h6 (λ { (n5 , h5) →
```

<!--en-->
The next five layers recover the tags `n4`{.Agda} to `n0`{.Agda} of the binary connectives and the atomic formulas. Each layer passes on the satisfaction of the formula beneath it.
<!--zh-->
接下来五重取回二元联结词与原子公式的标签 `n4`{.Agda} 至 `n0`{.Agda}。每一重都把其下公式的满足传给下一步。
<!--ja-->
次の五段は、二項結合子と原子論理式のタグ `n4`{.Agda} から `n0`{.Agda} を取り出す。各段は、その下にある論理式の充足を次へ渡す。
<!--/-->

```agda
        bind♯ h5 (λ { (n4 , h4) →
        bind♯ h4 (λ { (n3 , h3) →
        bind♯ h3 (λ { (n2 , h2) →
        bind♯ h2 (λ { (n1 , h1) →
        bind♯ h1 (λ { (n0 , h0) →
```

<!--en-->
Then come `E`{.Agda}, `C`{.Agda} and `T`{.Agda}. Every step stays inside the target, and none of the recovered sets escapes from it.
<!--zh-->
然后取回 `E`{.Agda}、`C`{.Agda} 和 `T`{.Agda}。每一步都留在目标之内，取回的集合没有一个逃出它。
<!--ja-->
続いて `E`{.Agda}、`C`{.Agda}、`T`{.Agda} を取り出す。どの段階も目標の内側にとどまり、取り出した集合は一つもそこから外へ出ない。
<!--/-->

```agda
        bind♯ h0 (λ { (E , hE') →
        bind♯ hE' (λ { (C , hC') →
        bind♯ hC' (λ { (T , hT') →
```

<!--en-->
The last layer, for `b`{.Agda}, is a `map♯`{.Agda}, which also splits the body into its seven conjuncts. The ten tag values are collected into a function `Fin 10 → S`{.Agda} by the local function `ν'`{.Agda}.
<!--zh-->
最后一重即 `b`{.Agda} 一重用 `map♯`{.Agda}，它同时把主体拆成七个合取项。十个标签的取值由局部函数 `ν'`{.Agda} 收集成函数 `Fin 10 → S`{.Agda}。
<!--ja-->
最後の `b`{.Agda} の段は `map♯`{.Agda} で処理し、本体を七つの連言肢にも分ける。十個のタグの値は、局所関数 `ν'`{.Agda} で関数 `Fin 10 → S`{.Agda} にまとめる。
<!--/-->

```agda
        map♯ (λ { (b , (hpin , (hnum , (hE , (hc , (hd , (ha , h12))))))) →
          let ν : Fin 10 → S
              ν = ν' n0 n1 n2 n3 n4 n5 n6 n7 n8 n9
```

<!--en-->
The reading `rd`{.Agda}, applied to the recovered data and to the satisfaction of `pin`{.Agda}, yields the carrier equation, and the calibration is read back by `nums-out`{.Agda}.
<!--zh-->
读法 `rd`{.Agda} 作用于取回的数据和 `pin`{.Agda} 的满足，得出载体等式；校准由 `nums-out`{.Agda} 读回。
<!--ja-->
取り出したデータと `pin`{.Agda} の充足に `rd`{.Agda} を適用して、台の等式を得る。校正は `nums-out`{.Agda} で読み戻す。
<!--/-->

```agda
          in ν , (E , (C , (T , (b , (rd ν E C T b hpin
             , ( nums-out ν E C T b γ hnum
```

<!--en-->
The certificates for the tower, the closure and the domain pass through unchanged.
<!--zh-->
塔、封闭性和定义域的证书原样通过。
<!--ja-->
塔、閉性、定義域の証明書はそのまま通る。
<!--/-->

```agda
             , ( hE
             , ( hc
             , ( hd
```

<!--en-->
Finally `appAt-adequate`{.Agda} turns the satisfaction of the application reader into the membership of the pair in `T`{.Agda}. The trailing arguments and brackets close the thirteen layers opened by `bind♯`{.Agda}.
<!--zh-->
最后，`appAt-adequate`{.Agda} 把应用读式的满足变回该对属于 `T`{.Agda}。末尾的参数与括号闭合由 `bind♯`{.Agda} 打开的十三重。
<!--ja-->
最後に、`appAt-adequate`{.Agda} が適用の読解式の充足を、対が `T`{.Agda} に属することへ戻す。末尾の引数と括弧は、`bind♯`{.Agda} で開いた十三段を閉じる。
<!--/-->

```agda
             , ( subst ⟨_⟩♯ (appAt-adequate Ti (sh14 x) (sh14 y) (ev ν E C T b γ)) ha
               , h12 )))))))))) })
          hT' }) }) }) }) }) }) }) }) }) }) }) }) })
        where
```

<!--en-->
The function `ν'`{.Agda} is the one place where the presentation differs: the formula has ten separate bound values, whereas the witness expects a single function on `Fin 10`{.Agda}. It is defined by cases on the index, and introduces no new tag and discards none.
<!--zh-->
`ν'`{.Agda} 是呈现方式不同的唯一之处：公式里是十个分开的约束值，而见证需要 `Fin 10`{.Agda} 上的一个函数。它按下标分情形定义，既不引入新的标签，也不丢弃任何标签。
<!--ja-->
`ν'`{.Agda} は、提示の仕方が違う唯一の箇所である。論理式には十個の別々の束縛された値があるのに対し、証人は `Fin 10`{.Agda} 上の一つの関数を期待する。これは添字による場合分けで定義され、新しいタグを導入することも、タグを捨てることもない。
<!--/-->

```agda
        ν' : S → S → S → S → S → S → S → S → S → S → Fin 10 → S
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 zero = a0
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc zero) = a1
```

<!--en-->
The arguments are passed in the order `n0`{.Agda} to `n9`{.Agda} in which `graphOn-out`{.Agda} recovered them, so `ν'`{.Agda}, applied to the ten tags, returns at the index `k`{.Agda} the tag found at position `NN k`{.Agda} of the frame.
<!--zh-->
参数按 `graphOn-out`{.Agda} 取回它们时的次序 `n0`{.Agda} 至 `n9`{.Agda} 传入，所以 `ν'`{.Agda} 作用于这十个标签后，在下标 `k`{.Agda} 处给出的就是框架中位置 `NN k`{.Agda} 处的标签。
<!--ja-->
引数は `graphOn-out`{.Agda} が取り出した順 `n0`{.Agda} から `n9`{.Agda} で渡されるので、十個のタグに適用した `ν'`{.Agda} が添字 `k`{.Agda} で返すのは、フレームの位置 `NN k`{.Agda} にあるタグである。
<!--/-->

```agda
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc zero)) = a2
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc zero))) = a3
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc zero)))) = a4
```

<!--en-->
Because `ν'`{.Agda} is defined by these clauses, its value at `f0`{.Agda} computes to the first argument, and likewise at every index. So `ev`{.Agda} applied to `ν'`{.Agda} is, by definition, the environment in which the recovered satisfactions live, and they pass to `rd`{.Agda} and `nums-out`{.Agda} without transport.
<!--zh-->
因为 `ν'`{.Agda} 由这些子句定义，它在 `f0`{.Agda} 处的值计算为第一个参数，每个下标处都是如此。所以 `ev`{.Agda} 作用于 `ν'`{.Agda} 按定义就是取回的满足所在的环境，它们无需传输即可交给 `rd`{.Agda} 与 `nums-out`{.Agda}。
<!--ja-->
`ν'`{.Agda} がこれらの節で定義されているので、`f0`{.Agda} での値は第一引数に計算され、どの添字でも同様である。よって `ν'`{.Agda} に `ev`{.Agda} を適用したものは、定義により、取り出した充足が住む環境そのものであり、それらは輸送なしに `rd`{.Agda} と `nums-out`{.Agda} へ渡される。
<!--/-->

```agda
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc zero))))) = a5
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc zero)))))) = a6
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc zero))))))) = a7
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = a8
        ν' a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = a9
```

</div>
</details>

<!--en-->
## The carrier taken from a variable

The first instance gets its carrier from the caller's environment. The witness type `GraphWitAt B x y γ`{.Agda} requires the carrier `b`{.Agda} to have the same underlying set as `lookup B γ`{.Agda}, the entry at position `B`{.Agda}, and the formula `satGraphAt B x y`{.Agda} uses the carrier condition `var Bi ≐ var (sh14 B)`{.Agda}. Because the carrier stays a variable of the caller's environment, the formula remains meaningful when later formulas add binders around it. The formula is opaque, so that larger descriptions use it as one relation, and its two readings are the public way to establish or consume a satisfaction.
<!--zh-->
## 由变元提供载体

第一个实例的载体取自调用者的环境。见证类型 `GraphWitAt B x y γ`{.Agda} 要求载体 `b`{.Agda} 与 `lookup B γ`{.Agda}，即位置 `B`{.Agda} 处的元素，有相同的[底层]{.gloss}集合，而公式 `satGraphAt B x y`{.Agda} 采用载体条件 `var Bi ≐ var (sh14 B)`{.Agda}。载体始终是调用者环境中的一个变元，所以后续公式在它外面添加约束子时，该公式仍有意义。公式是不透明的，使更大的描述把它当作一个整体的关系来用；它的两个读法是建立或使用满足的公开途径。
<!--ja-->
## 変数で与える台

最初の実例は、台を呼び出し側の環境から取る。証人の型 `GraphWitAt B x y γ`{.Agda} は、台 `b`{.Agda} が `lookup B γ`{.Agda}、すなわち位置 `B`{.Agda} の要素と基礎となる集合が等しいことを要求し、論理式 `satGraphAt B x y`{.Agda} は台の条件 `var Bi ≐ var (sh14 B)`{.Agda} を用いる。台は呼び出し側の環境の変数のままなので、後の論理式がその外側に束縛子を加えても、この論理式は意味をもち続ける。論理式は opaque であり、より大きな記述はそれを一つの関係として用いる。その二つの読解が、充足を確立し、また利用する公開された手段である。
<!--/-->

```agda
GraphWitAt : ∀ {n} → Fin n → Fin n → Fin n → Vec S n → Type (ℓ-suc ℓ)
GraphWitAt B x y γ = GraphWitOn (lookup B γ) x y γ
opaque
  satGraphAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  satGraphAt B x y = satGraphOn (var Bi ≐ var (sh14 B)) x y
```

<!--en-->
**Lemma** (`graphAt-in`{.Agda}) A witness under the sheaf existential gives a satisfaction of `satGraphAt B x y`{.Agda} at any environment `γ`{.Agda}. This is `graphOn-in`{.Agda} at the carrier condition `var Bi ≐ var (sh14 B)`{.Agda}.
<!--zh-->
**引理** (`graphAt-in`{.Agda}) 在任何环境 `γ`{.Agda} 中，层化存在量化之下的见证给出 `satGraphAt B x y`{.Agda} 的满足。这是 `graphOn-in`{.Agda} 在载体条件 `var Bi ≐ var (sh14 B)`{.Agda} 下的实例。
<!--ja-->
**補題** (`graphAt-in`{.Agda}) 任意の環境 `γ`{.Agda} で、層化存在量化の下の証人は `satGraphAt B x y`{.Agda} の充足を与える。これは台の条件 `var Bi ≐ var (sh14 B)`{.Agda} における `graphOn-in`{.Agda} である。
<!--/-->

```agda
opaque
  unfolding satGraphAt
  graphAt-in : ∀ {n} (B x y : Fin n) (γ : Vec S n)
             → ∥ GraphWitAt B x y γ ∥♯[ ℓ ] → ⟨ γ ⊨̃ satGraphAt B x y ⟩♯
```

<!--en-->
**Proof** The reading `rd`{.Agda} is the identity, because the satisfaction of a variable equation is exactly the equation between underlying sets that the witness stores. The definition of `satGraphAt`{.Agda} is unfolded only in this block.
<!--zh-->
**证明** 读法 `rd`{.Agda} 是恒等映射，因为变元等式的满足恰是见证所保存的[底层]{.gloss}集合之间的等式。`satGraphAt`{.Agda} 的定义只在这一块中展开。
<!--ja-->
**証明** 読解 `rd`{.Agda} は恒等である。変数の等式の充足は、証人が保持する基礎となる集合の間の等式そのものだからである。`satGraphAt`{.Agda} の定義は、このブロックの中でだけ展開される。
<!--/-->

```agda
  graphAt-in B x y γ =
    graphOn-in (var Bi ≐ var (sh14 B)) (lookup B γ) x y γ (λ _ _ _ _ _ e → e)
```

<!--en-->
**Lemma** (`graphAt-out`{.Agda}) Conversely, a satisfaction of `satGraphAt B x y`{.Agda} gives a witness under the sheaf existential. A consumer may eliminate the resulting sheaf existential when it proves a sheaf, but it cannot retain a chosen tower, key set or table.
<!--zh-->
**引理** (`graphAt-out`{.Agda}) 反过来，`satGraphAt B x y`{.Agda} 的满足在层化存在量化之下给出一个见证。使用者在证明一个[层]{.term-ref #sheaf}时可以消去这个层化存在量化，但不能保留某个选定的塔、键集或表。
<!--ja-->
**補題** (`graphAt-out`{.Agda}) 逆に、`satGraphAt B x y`{.Agda} の充足は、層化存在量化の下で証人を与える。使う側は、層を証明するときにこの層化存在量化を除去できるが、選ばれた塔、鍵集合、表を保持することはできない。
<!--/-->

```agda
  graphAt-out : ∀ {n} (B x y : Fin n) (γ : Vec S n)
              → ⟨ γ ⊨̃ satGraphAt B x y ⟩♯ → ∥ GraphWitAt B x y γ ∥♯[ ℓ ]
```

<!--en-->
**Proof** This is `graphOn-out`{.Agda} with the identity as the reading `rd`{.Agda}, for the same reason as above.
<!--zh-->
**证明** 这是以恒等映射作读法 `rd`{.Agda} 的 `graphOn-out`{.Agda}，理由同上。
<!--ja-->
**証明** 読解 `rd`{.Agda} を恒等とした `graphOn-out`{.Agda} であり、理由は上と同じである。
<!--/-->

```agda
  graphAt-out B x y γ =
    graphOn-out (var Bi ≐ var (sh14 B)) (lookup B γ) x y γ (λ _ _ _ _ _ h → h)
```

<!--en-->
## The carrier taken as a constant

The second instance is for a carrier `B`{.Agda} that is already an element of `S`{.Agda}. The pin `var Bi ≐ con B`{.Agda} names it as a constant, so the formula `satGraph B`{.Agda} has exactly two free positions: `suc zero`{.Agda} for the key and `zero`{.Agda} for the value. In the environment `y ∷ x ∷ []`{.Agda} the value is innermost, so a witness `GraphWit B x y`{.Agda} says that the candidate table contains the pair of the key `x`{.Agda} and the value `y`{.Agda}. The key set of such a witness is only locally closed, and the definition does not identify it with the set of all keys of genuine formulas.
<!--zh-->
## 把载体固定为常元

第二个实例用于已经是 `S`{.Agda} 的元素的载体 `B`{.Agda}。载体条件 `var Bi ≐ con B`{.Agda} 把它作为常元点名，所以公式 `satGraph B`{.Agda} 恰有两个自由位置：`suc zero`{.Agda} 对应键，`zero`{.Agda} 对应取值。在环境 `y ∷ x ∷ []`{.Agda} 中，取值在最内层，所以见证 `GraphWit B x y`{.Agda} 说候选表含有键 `x`{.Agda} 与取值 `y`{.Agda} 所成的对。这样一个见证的键集只是局部封闭，定义并不把它与全部真实公式的键所成的集合等同起来。
<!--ja-->
## 定数として固定した台

第二の実例は、すでに `S`{.Agda} の要素である台 `B`{.Agda} のためのものである。台の条件 `var Bi ≐ con B`{.Agda} はそれを定数として名指すので、論理式 `satGraph B`{.Agda} の自由な位置はちょうど二つ、鍵のための `suc zero`{.Agda} と値のための `zero`{.Agda} である。環境 `y ∷ x ∷ []`{.Agda} では値が最も内側にあるので、証人 `GraphWit B x y`{.Agda} は、候補の表が鍵 `x`{.Agda} と値 `y`{.Agda} の対を含むことを述べる。このような証人の鍵集合は局所的に閉じているだけで、定義はそれを実際の論理式の鍵すべての集合と同一視しない。
<!--/-->

```agda
opaque
  satGraph : S → Formula S 2
  satGraph B = satGraphOn (var Bi ≐ con B) (suc zero) zero
GraphWit : (B x y : S) → Type (ℓ-suc ℓ)
GraphWit B x y = GraphWitOn B (suc zero) zero (y ∷ x ∷ [])
```

<!--en-->
**Lemma** (`graph-in`{.Agda}) A witness under the sheaf existential gives a satisfaction of the binary formula `satGraph B`{.Agda} in the environment `y ∷ x ∷ []`{.Agda}.
<!--zh-->
**引理** (`graph-in`{.Agda}) 层化存在量化之下的见证，在环境 `y ∷ x ∷ []`{.Agda} 中给出二元公式 `satGraph B`{.Agda} 的满足。
<!--ja-->
**補題** (`graph-in`{.Agda}) 層化存在量化の下の証人は、環境 `y ∷ x ∷ []`{.Agda} で二項の論理式 `satGraph B`{.Agda} の充足を与える。
<!--/-->

```agda
opaque
  unfolding satGraph
  graph-in : (B x y : S) → ∥ GraphWit B x y ∥♯[ ℓ ] → ⟨ (y ∷ x ∷ []) ⊨̃ satGraph B ⟩♯
```

<!--en-->
**Proof** The constant pin reads as the identity, since satisfying the equation `var Bi ≐ con B`{.Agda} is the equation between underlying sets that the witness stores. So the lemma is `graphOn-in`{.Agda} with the identity as the reading `rd`{.Agda}.
<!--zh-->
**证明** 常元形式的载体条件的读法是恒等映射，因为等式 `var Bi ≐ con B`{.Agda} 的满足恰是见证所保存的[底层]{.gloss}集合之间的等式。所以这一引理就是以恒等映射作读法 `rd`{.Agda} 的 `graphOn-in`{.Agda}。
<!--ja-->
**証明** 定数の台の条件の読解は恒等である。等式 `var Bi ≐ con B`{.Agda} の充足は、証人が保持する基礎となる集合の間の等式そのものだからである。したがってこの補題は、読解 `rd`{.Agda} を恒等とした `graphOn-in`{.Agda} である。
<!--/-->

```agda
  graph-in B x y =
    graphOn-in (var Bi ≐ con B) B (suc zero) zero (y ∷ x ∷ []) (λ _ _ _ _ _ e → e)
```

<!--en-->
**Lemma** (`graph-out`{.Agda}) Conversely, a satisfaction of `satGraph B`{.Agda} in the environment `y ∷ x ∷ []`{.Agda} gives a witness under the sheaf existential. Together with `graph-in`{.Agda}, this makes `satGraph B`{.Agda} a stable binary relation: it holds of a key and a value exactly when a suitable candidate table exists in the sense of the sheaf existential.
<!--zh-->
**引理** (`graph-out`{.Agda}) 反过来，`satGraph B`{.Agda} 在环境 `y ∷ x ∷ []`{.Agda} 中的满足在层化存在量化之下给出一个见证。与 `graph-in`{.Agda} 合起来，这使 `satGraph B`{.Agda} 成为一个稳定的二元关系：它对一个键和一个取值成立，当且仅当在层化存在量化的意义下存在合适的候选表。
<!--ja-->
**補題** (`graph-out`{.Agda}) 逆に、`satGraph B`{.Agda} の環境 `y ∷ x ∷ []`{.Agda} での充足は、層化存在量化の下で証人を与える。`graph-in`{.Agda} と合わせて、これにより `satGraph B`{.Agda} は安定した二項関係になる。それが鍵と値について成り立つのは、層化存在量化の意味でふさわしい候補の表が存在するときであり、かつそのときに限る。
<!--/-->

```agda
  graph-out : (B x y : S) → ⟨ (y ∷ x ∷ []) ⊨̃ satGraph B ⟩♯ → ∥ GraphWit B x y ∥♯[ ℓ ]
```

<!--en-->
**Proof** This is `graphOn-out`{.Agda} with the identity as the reading `rd`{.Agda}.
<!--zh-->
**证明** 这是以恒等映射作读法 `rd`{.Agda} 的 `graphOn-out`{.Agda}。
<!--ja-->
**証明** 読解 `rd`{.Agda} を恒等とした `graphOn-out`{.Agda} である。
<!--/-->

```agda
  graph-out B x y =
    graphOn-out (var Bi ≐ con B) B (suc zero) zero (y ∷ x ∷ []) (λ _ _ _ _ _ h → h)
```

<!--en-->
## Recap

The formula `satGraph B`{.Agda} writes down, inside `L`, the existence of a candidate table that records a given key and value. Its witnesses are flat records of tags, tower, key set and table (`GraphWit`{.Agda}), and `graph-in`{.Agda} and `graph-out`{.Agda} identify the satisfaction of the formula with the sheaf existence of such a record. No table is chosen. Uniqueness of the value at a key comes from the pinned recursion proved earlier, and the next chapter combines it with this existence: it takes `satGraph B`{.Agda} as the graph of a recursion over all codes.
<!--zh-->
## 小结

公式 `satGraph B`{.Agda} 在 `L` 之内写下了存在一张候选表记录某个给定的键与取值这一事实。它的见证是由标签、塔、键集和表组成的平铺记录 (`GraphWit`{.Agda})，而 `graph-in`{.Agda} 与 `graph-out`{.Agda} 把该公式的满足等同于这种记录的层化存在。没有选定任何表。键处取值的唯一性来自前面证明的固定递归，下一章把它与这里的存在性结合起来：它把 `satGraph B`{.Agda} 当作全部码上的递归的图。
<!--ja-->
## まとめ

論理式 `satGraph B`{.Agda} は、与えられた鍵と値を記録する候補の表が存在することを、`L` の内部で書き下す。その証人は、タグ、塔、鍵集合、表からなる平らな記録 (`GraphWit`{.Agda}) であり、`graph-in`{.Agda} と `graph-out`{.Agda} は、この論理式の充足をそのような記録の層化存在と同一視する。表は選ばれない。鍵での値の一意性は、先に証明した固定された再帰から得られる。次章は `satGraph B`{.Agda} をすべての符号上の再帰のグラフとして用い、その一意性をここでの存在と組み合わせる。
<!--/-->
