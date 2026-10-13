```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Models of ZF and ZFC
<!--zh-->
# ZF 与 ZFC 的模型
<!--ja-->
# ZF と ZFC のモデル
<!--/-->

```agda
open import Base.Prelude using ( Type; ℓ-suc )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; Extracts; module TruthView )
```

<!--en-->
The module signature says what kind of thing will be studied. `𝒮` is a `ZFStructure` with carrier in `Type (ℓ-suc ℓ)` whose equality `≈ˢ` and membership `∈ˢ` take values in a set `Ω` of truth values. The second parameter `𝒯` says how these truth values are read: it gives a [truth-value object]{.term-ref #truth-value-object} over every carrier in `Type (ℓ-suc ℓ)`, all with values in `Ω`. The axioms quantify over the carrier `S`, so they use the object `𝒯 S`; the axiom of infinity also quantifies over the natural numbers and uses the object over them. The book has two such families, `sheafTruth` in the null propositions `Ω♯⁺ ℓ`, which gives the strong form that constructions provide, and `stableTruth` in the stable propositions `Ω♯ (ℓ-suc ℓ)`, which gives the [stable reading]{.term-ref #stable-reading}, the logic in which the book states set theory; the axioms below are stated once for both. The parameter `{ℓ}` is a universe level, and it stays fixed throughout: the carrier `S` lives in `Type (ℓ-suc ℓ)`, the truth values in `Type (ℓ-suc (ℓ-suc ℓ))`, and statements quantifying over all classes on `S`, such as the axioms themselves, land in `Type (ℓ-suc (ℓ-suc ℓ))` as well.
<!--zh-->
模块签名说明了要研究的对象类型。`𝒮` 是一个 `ZFStructure`，其载体在 `Type (ℓ-suc ℓ)`，等词 `≈ˢ` 与元素 `∈ˢ` 取值于真值集合 `Ω`。第二个参数 `𝒯` 说明怎样读这些真值：它对 `Type (ℓ-suc ℓ)` 中的每个载体给出一个取值于 `Ω` 的[真值对象]{.term-ref #truth-value-object}。公理量化载体 `S`，所以用到对象 `𝒯 S`；无穷公理还量化自然数，用到自然数上的对象。本书有两个这样的族：零化命题 `Ω♯⁺ ℓ` 中的 `sheafTruth`，它给出构造所提供的强形式；以及稳定命题 `Ω♯ (ℓ-suc ℓ)` 中的 `stableTruth`，它给出[稳定读法]{.term-ref #stable-reading}，即本书陈述集合论所用的逻辑。下面的公理对两者只陈述一次。参数 `{ℓ}` 是宇宙等级，全程固定：载体 `S` 住在 `Type (ℓ-suc ℓ)`，真值住在 `Type (ℓ-suc (ℓ-suc ℓ))`，而量化 `S` 上全部类的陈述，即公理本身，也落在 `Type (ℓ-suc (ℓ-suc ℓ))`。
<!--ja-->
モジュールのシグネチャは、調べる対象の種類を示す。`𝒮` は台が `Type (ℓ-suc ℓ)` にあり、等号 `≈ˢ` と所属 `∈ˢ` が真理値の集合 `Ω` に値をとる `ZFStructure` である。第二のパラメータ `𝒯` は、これらの真理値の読み方を定める。`Type (ℓ-suc ℓ)` のすべての台の上に、`Ω` に値をとる[真理値対象]{.term-ref #truth-value-object}を一つずつ与えるのである。公理は台 `S` を量化するので対象 `𝒯 S` を使い、無限公理は自然数も量化するので自然数の上の対象も使う。本書にはそのような族が二つある。構成が与える強い形を与える、零化命題 `Ω♯⁺ ℓ` での `sheafTruth` と、[安定な読み方]{.term-ref #stable-reading}、すなわち本書が集合論を述べる論理を与える、安定な命題 `Ω♯ (ℓ-suc ℓ)` での `stableTruth` であり、以下の公理は両方に対して一度だけ述べられる。パラメータ `{ℓ}` は宇宙レベルであり、全体を通して固定される。台 `S` は `Type (ℓ-suc ℓ)` に、真理値は `Type (ℓ-suc (ℓ-suc ℓ))` に住み、`S` 上のすべてのクラスを量化する命題、つまり公理そのものも `Type (ℓ-suc (ℓ-suc ℓ))` に置かれる。
<!--/-->

```agda
module FOL.ZFModel {ℓ} {Ω : Type (ℓ-suc (ℓ-suc ℓ))} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
                   (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ)) where
```

```agda
open import Base.Prelude
open import FOL.Syntax using ( Formula; var; con; _∈̇_ )
open import FOL.LevyHierarchy using ( Δ₀ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Semantics 𝒮 (𝒯 (ZFStructure.S 𝒮)) using ( module At )
```

<!--en-->

A bare structure becomes a [model]{.term-ref #model} of set theory by supplying witnesses for the ZF axioms. This chapter develops that road in stages: it says what it means for a set to realize a class, proves [realizers]{.term-intro #realizer} unique from an explicit extensionality argument, introduces a description operator that reads a set back off its unique existence, states each axiom once as a named type, and collects the named axioms into a record. It then extends a ZF [model]{.term-ref #model} to ZFC with the axiom of choice, and closes by splitting the record into ledger records that reuse the same named axioms.

Nothing in a bare structure yet deserves the name set theory. Its membership relation need not admit an empty set, need not pair two elements, and need not gather the subsets of anything. What a universe of sets must provide is exactly what the **axioms of ZF** say, and this chapter states them. A **[model]{.term-ref #model} of ZF** is a structure whose fields supply the axioms, so "`𝒮` satisfies ZF" means precisely that such a witness exists at `𝒮`.

The setting is fixed once here: equality and membership in `𝒮` take values in `Ω` and are read through `𝒯`, and the module runs entirely at one universe level `ℓ` with its axioms living in `Type (ℓ-suc (ℓ-suc ℓ))`.
<!--zh-->

一个裸结构通过为 ZF 公理提供见证而成为集合论[模型]{.term-ref #model}。本章分几步走完这条路：先说明集合何时实现一个类，再由显式的外延性论证证明[实现者]{.term-intro #realizer}的唯一性，引入一个从唯一存在读出集合的摹状词算子，然后把每条公理各自陈述一次，写成具名类型，再把这些具名公理汇成一个 record。随后加入选择公理，把 ZF [模型]{.term-ref #model}扩展为 ZFC [模型]{.term-ref #model}；最后把这个 record 拆成记录账目的几个 record，它们沿用同样的具名公理。

裸结构中还没有任何东西配得上「集合论」之名。它的成员关系未必容纳空集，未必能配对两个元素，也未必能聚出子集。一个集合宇宙必须提供什么，正是 **ZF 公理**所陈述的内容，本章把它们一一写出。**ZF [模型]{.term-ref #model}**是其字段供给这些公理的结构，因此「`𝒮` 满足 ZF」恰是说：这样的见证在 `𝒮` 处存在。

设定在此一次确定：`𝒮` 的等词与成员关系取值于 `Ω`，并经 `𝒯` 来读；整个模块在同一个宇宙等级 `ℓ` 上运行，而它的公理住在 `Type (ℓ-suc (ℓ-suc ℓ))` 中。
<!--ja-->

公理を持たない構造は、ZF の各公理の証人を与えることで集合論の[モデル]{.term-ref #model}になる。本章ではこの道を段階を追って進める。まず集合がいつクラスを実現するかを定め、明示的な外延性の議論から[実現者]{.term-intro #realizer}の一意性を証明し、一意存在から集合を読み出す確定記述の演算子を導入し、各公理を名前つきの型として一度だけ述べ、それらを record にまとめる。続いて選択公理を加えて ZF [モデル]{.term-ref #model}を ZFC [モデル]{.term-ref #model}へ拡張し、最後にこの record を帳簿の record に分割する。分割した record も同じ名前つきの公理を使う。

裸の構造には、集合論の名に値するものはまだ何もない。その所属関係が空集合を許すとは限らず、二つの要素を対にできるとも、何かの部分集合を集められるとも限らない。集合の宇宙が何を提供しなければならないかは、まさに **ZF 公理**の述べる通りであり、本章はそれを書き下ろす。**ZF [モデル]{.term-ref #model}**とは、そのフィールドが公理を供給する構造であり、「`𝒮` が ZF を満たす」とは、そのような証人が `𝒮` で存在することを意味するにすぎない。

設定はここで一度だけ確定する。`𝒮` の等号と所属は `Ω` に値を取り、`𝒯` を通して読まれる。モジュール全体が同じ宇宙レベル `ℓ` で動作し、公理は `Type (ℓ-suc (ℓ-suc ℓ))` に住む。
<!--/-->

<!--en-->
The axioms assert facts directly in `Ω`{.Agda}. Their constant interpretation is the canonical one from the semantics chapter: the constant domain is the carrier itself and the interpretation is `id`{.Agda}, so a constant appearing in a formula simply *is* the set it names.
<!--zh-->
这些公理直接在 `Ω`{.Agda} 中断言事实。常元解释取语义章的典范情形：常元域就是载体自身，解释就是 `id`{.Agda}，于是公式里出现的常元就**是**它指名的那个集合。
<!--ja-->
これらの公理は事実を `Ω`{.Agda} で直接主張する。定数の解釈には意味論の章の正準なものを採る。定数域は台そのものであり、解釈は `id`{.Agda} なので、論理式に現れる定数は、まさにその名が指す集合**そのもの**である。
<!--/-->

<!--en-->
The working vocabulary for the axioms is assembled here. The syntax chapter supplies `Formula`{.Agda}, the membership symbol `∈̇`{.Agda}, and the constructors `var`{.Agda} and `con`{.Agda}; separation and replacement will take formulas as genuine inputs. The semantics chapter contributes the module `At`, which fixes a constant interpretation and exposes satisfaction for formulas at it. From the host library come `Σ≡Prop`{.Agda}, used to reduce a path of dependent pairs whose second components are propositions, and the empty type `⊥₀`. The chapter on structures supplies, besides `TruthView`{.Agda}, the property `Extracts`{.Agda} of a truth-value object that yields unique witnesses as data, which the axiom of replacement will use. The chapter on sheafified accessibility supplies the module `Sheafified`{.Agda}, whose well-foundedness `WellFounded♯` is what foundation will record.
<!--zh-->
这里汇集公理所需的工作词汇。语法章提供 `Formula`{.Agda}、元素符号 `∈̇`{.Agda} 与构造子 `var`{.Agda}、`con`{.Agda}；分离与替换将把公式作为真正的输入。语义章贡献模块 `At`，它固定一个常元解释，并给出该解释下公式的满足关系。宿主库则提供 `Σ≡Prop`{.Agda} (用于化归第二分量为命题的依值对的路径) 与空类型 `⊥₀`。结构一章除 `TruthView`{.Agda} 之外，还提供真值对象的性质 `Extracts`{.Agda}，即能把唯一的见证作为数据给出，替换公理将用到它。层化可及性一章提供模块 `Sheafified`{.Agda}，基础公理将要记录的就是其中的良基性 `WellFounded♯`。
<!--ja-->
ここで公理に必要な作業用の語彙をそろえる。構文の章は `Formula`{.Agda}、所属記号 `∈̇`{.Agda}、構成子 `var`{.Agda} と `con`{.Agda} を供給し、分出と置換は論理式を本物の入力として受け取ることになる。意味論の章はモジュール `At` を提供する。これは定数解釈を一つに固定し、その解釈での論理式の充足を公開する。ホストのライブラリからは、第二成分が命題である依存対のパスを帰着させる `Σ≡Prop`{.Agda} と、空の型 `⊥₀` が来る。構造の章は `TruthView`{.Agda} のほかに、一意な証人をデータとして与えるという真理値対象の性質 `Extracts`{.Agda} を供給し、置換公理がこれを使う。層化された到達可能性の章はモジュール `Sheafified`{.Agda} を供給し、基礎の公理が記録するのはその整礎性 `WellFounded♯` である。
<!--/-->

<!--en-->
Three openings put the structure, connective and satisfaction names into scope. Opening `TruthView 𝒮 (𝒯 (ZFStructure.S 𝒮))` brings the structure's carrier `S`, its h-set certificate, and the two truth-valued relations `≈ˢ` and `∈ˢ`, together with the Type-valued reading `∈ᵗ`{.Agda} of membership; its second argument is the truth-value object over the carrier. The fields of that object are used qualified, through the private name `T`, as in `T.⟨ a ⟩`, `a T.∧ b` and `T.∃[ f ]`, and those of the object over the natural numbers, lifted to `Type (ℓ-suc ℓ)`, through the name `N`. Finally, opening `At S id`{.Agda} instantiates the satisfaction relation `_⊨_`{.Agda} at the canonical constant interpretation, where a constant denotes itself, so a free variable slot in a formula is read as membership of a specific set.
<!--zh-->
三个 open 把结构、联结词与满足关系的名字带入作用域。打开 `TruthView 𝒮 (𝒯 (ZFStructure.S 𝒮))` 得到结构的载体 `S`、其 h-集合性证据，以及两个真值关系 `≈ˢ` 与 `∈ˢ`，连同元素的 Type 值读法 `∈ᵗ`{.Agda}；其第二个参数是载体上的真值对象。该对象的字段经私有名字 `T` 限定地使用，如 `T.⟨ a ⟩`、`a T.∧ b` 与 `T.∃[ f ]`；提升到 `Type (ℓ-suc ℓ)` 的自然数上的对象的字段则经名字 `N` 使用。最后，打开 `At S id`{.Agda} 在典范常元解释下实例化满足关系 `_⊨_`{.Agda}，其中常元指自身，于是公式中的自由变元槽就被读作对某个具体集合的成员关系。
<!--ja-->
三つの open が構造、結合子、充足関係の名前をスコープに入れる。`TruthView 𝒮 (𝒯 (ZFStructure.S 𝒮))` を開くと、構造の台 `S`、その h-集合性の証拠、真理値を返す二つの関係 `≈ˢ` と `∈ˢ`、さらに所属の Type 値の読み `∈ᵗ`{.Agda} が得られる。第二引数は台の上の真理値対象である。その対象のフィールドは非公開の名前 `T` を通して修飾して使い、`T.⟨ a ⟩`、`a T.∧ b`、`T.∃[ f ]` のように書く。`Type (ℓ-suc ℓ)` へ持ち上げた自然数の上の対象のフィールドは、名前 `N` を通して使う。最後に `At S id`{.Agda} を開くと、充足関係 `_⊨_`{.Agda} が正準な定数解釈で具体化される。そこでは定数が自分自身を指すので、論理式の自由変数の枠は、特定の集合への所属として読まれる。
<!--/-->

```agda
open TruthView 𝒮 (𝒯 (ZFStructure.S 𝒮))
private module T = TruthValues (𝒯 (ZFStructure.S 𝒮))
private module N = TruthValues (𝒯 (Lift {ℓ-zero} {ℓ-suc ℓ} ℕ))

open At S id using ( _⊨_ )
```

<!--en-->
## Realizing a class as a set

Nearly every axiom to come has the same shape: *there is a set whose members are exactly the so-and-so*. Pin down the "so-and-so" first. A **class** is a predicate on the carrier valued in the truth values, `S → Ω`: something whose membership can be stated, with no promise that any set collects it. (Classes have already appeared in disguise: the restriction `𝒮 ↾ M` of the structure chapter cuts along a proposition-valued predicate `M` of the same kind.) This section defines when a set realizes a class, observes that realization is itself a proposition, and packages the two together.
<!--zh-->
## 把类实现为集合

接下来的公理几乎全是同一个形状：**存在一个集合，其元素恰好是如此这般者**。先把「如此这般」说清楚。**类**是载体上取值于真值的谓词 `S → Ω`：可以对它谈论成员关系，却不保证有集合恰好收齐它的全部元素。(类在前面已经出现过：结构章的限制 `𝒮 ↾ M` 正是沿同类的命题值谓词 `M` 进行的。) 本节定义集合何时实现一个类，指出实现本身是命题，并把两者打包在一起。
<!--ja-->
## クラスを集合として実現する

これから出てくる公理はほとんどすべて同じ形をしている。**ある集合が存在して、その要素がちょうどかくかくしかじかである**。まず「かくかくしかじか」をはっきりさせよう。**クラス**とは台の上の真理値に値をとる述語 `S → Ω` のことである。所属を語ることはできるが、それを集める集合があるとは限らない。(クラスはすでに別の姿で現れている。構造の章の制限 `𝒮 ↾ M` は、まさに同種の命題値の述語 `M` に沿って切り取る操作であった。) 本節では、集合がいつクラスを実現するかを定義し、実現そのものが命題であることを見て、両者を一つにまとめる。
<!--/-->

<!--en-->
The definition of realization is deliberately pointwise. `IsSetOf Q b` holds when for *every* element `x` of the carrier, the truth value `x ∈ˢ b` is equal, as an element of `Ω`, to the class value `Q x`. There is no formula, no syntax, and no reduction here: the comparison is direct equality of truth values. This type lives in `Type (ℓ-suc (ℓ-suc ℓ))` because it quantifies over all of `S`, matching where the axioms themselves will live.
<!--zh-->
实现的定义刻意采取逐点形式。`IsSetOf Q b` 说：对载体的**每个**元素 `x`，真值 `x ∈ˢ b` 作为 `Ω` 的元素等于类的值 `Q x`。这里没有公式、没有语法、也没有化归：比较就是真值之间的直接相等。该类型住在 `Type (ℓ-suc (ℓ-suc ℓ))`，因为它量化了整个 `S`，与公理本身所在的位置一致。
<!--ja-->
実現の定義は意図的に各点ごとの形をしている。`IsSetOf Q b` は、台の**すべての**要素 `x` について、真理値 `x ∈ˢ b` が `Ω` の要素としてクラスの値 `Q x` に等しいときに成る。ここに公式も構文も簡約もなく、比較は真理値の直接的な等式である。この型は `S` 全体を量化するため `Type (ℓ-suc (ℓ-suc ℓ))` に住み、公理そのものの住処と一致する。
<!--/-->

```agda
IsSetOf : (S → Ω) → S → Type (ℓ-suc (ℓ-suc ℓ))
IsSetOf Q b = (x : S) → (x ∈ˢ b) ≡ Q x

isPropIsSetOf : (Q : S → Ω) (b : S) → isProp (IsSetOf Q b)
isPropIsSetOf Q b = isPropΠ (λ x → T.isSetΩ _ _)

SetOf : (S → Ω) → Type (ℓ-suc (ℓ-suc ℓ))
```

<!--en-->
That realization is propositional, not a heavier piece of data, is checked now. The function type `(x : S) → (x ∈ˢ b) ≡ Q x` is a proposition precisely because each value of the family is: `T.isSetΩ` says that `Ω` is an h-set, so the path type between any two of its elements is a proposition; `isPropΠ`{.Agda} lifts the pointwise fact to the whole function type. Hence `SetOf Q`{.Agda}, a dependent pair of a candidate set `b` and evidence `IsSetOf Q b`, still has propositional second components, a fact used repeatedly later.
<!--zh-->
实现是命题而不是更重的数据，这一点现在检验。函数类型 `(x : S) → (x ∈ˢ b) ≡ Q x` 是命题，恰因这族类型的每个取值都是命题：`T.isSetΩ` 说明 `Ω` 是 h-集合，因此其中任意两个元素之间的路径类型都是命题；`isPropΠ`{.Agda} 把逐点事实提升到整个函数类型。于是 `SetOf Q`{.Agda}，即候选集合 `b` 与证据 `IsSetOf Q b` 组成的依值对，其第二分量仍是命题，这一事实后面会反复使用。
<!--ja-->
実現がより重いデータではなく命題であることを、ここで確かめる。関数型 `(x : S) → (x ∈ˢ b) ≡ Q x` が命題なのは、この型族の各値が命題だからである。`T.isSetΩ` は `Ω` が h-集合であることを述べるので、その任意の二要素の間のパス型は命題になる。`isPropΠ`{.Agda} がこの各点の事実を関数型全体へ持ち上げる。したがって `SetOf Q`{.Agda}、つまり候補の集合 `b` と証拠 `IsSetOf Q b` の依存対は、第二成分が命題である対のままである。この事実は後で繰り返し使われる。
<!--/-->

```agda
SetOf Q = Σ[ b ∶ S ] IsSetOf Q b
```

<!--en-->
How many realizers can one class have? The answer depends on **extensionality**, the first axiom of ZF: sets with the same members are equal. Its statement `Extensionality`{.Agda} turns pointwise agreement of membership truth values, `(x ∈ˢ a) ≡ (x ∈ˢ b)` for every `x`, into a path `a ≡ b`. It is named here, ahead of the other axioms, because the uniqueness of realizers needs it now; the record of axioms will take it as its first field.
<!--zh-->
一个类能有几个实现者？答案取决于**外延公理**，即 ZF 的第一条公理：元素相同的集合相等。它的陈述 `Extensionality`{.Agda} 把元素真值的逐点一致，即对每个 `x` 都有 `(x ∈ˢ a) ≡ (x ∈ˢ b)`，变成路径 `a ≡ b`。它先于其他公理在这里命名，因为实现者的唯一性现在就需要它；公理的 record 将把它作为第一个字段。
<!--ja-->
一つのクラスに実現者はいくつあり得るであろうか。答えは**外延性公理**、すなわち ZF の最初の公理に依存する。同じ要素をもつ集合は等しい、という公理である。その言明 `Extensionality`{.Agda} は、所属の真理値が各点で一致すること、つまりすべての `x` について `(x ∈ˢ a) ≡ (x ∈ˢ b)` であることを、パス `a ≡ b` に変える。実現者の一意性がいますぐそれを必要とするので、他の公理に先立ってここで名前を与える。公理の record は、これを最初のフィールドとして受け取る。
<!--/-->

```agda
Extensionality : Type (ℓ-suc (ℓ-suc ℓ))
Extensionality = {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b
```

<!--en-->
Under extensionality a class has at most one realizer, in the strong, structural sense: any single realizer makes the whole type of realizers contractible. The lemma takes extensionality as an explicit input, because the record that will provide it has not been defined yet.
<!--zh-->
在外延公理之下，一个类至多有一个实现者，而且是结构意义上的强「至多一」：任何一个实现者都使实现者的整个类型可缩。这条引理把外延性作为显式输入，因为提供外延性的 record 此时还没有定义。
<!--ja-->
外延性の下では、クラスの実現者は高々一つであり、しかも強い構造的な意味でそうである。どれか一つの実現者が、実現者全体の型を可縮にする。この補題が外延性を明示的な入力として受け取るのは、それを提供する record がまだ定義されていないからである。
<!--/-->

<!--en-->
Given a realizer `(b , sp)`{.Agda} of the class `Q`, the contraction sends any other realizer `(b' , sp')`{.Agda} to a path into it. The path in the first component is extensionality applied to `λ x → sp x ∙ sym (sp' x)`: at each `x`, the two specifications give paths `x ∈ˢ b ≡ Q x` and `x ∈ˢ b' ≡ Q x`, and composing the first with the reverse of the second yields `x ∈ˢ b ≡ x ∈ˢ b'`, exactly what extensionality turns into `b ≡ b'`. The second component is disposed of by `Σ≡Prop`{.Agda}, which is legitimate because `isPropIsSetOf` says the specifications of any two realizers are equal. Note the argument shape: the class `Q` and one realizer are explicit inputs, so the conclusion is literally that the type `SetOf Q`{.Agda} is contractible with the given realizer as center.
<!--zh-->
给定类 `Q` 的一个实现者 `(b , sp)`{.Agda}，收缩把任何其他实现者 `(b' , sp')`{.Agda} 映到通向它的路径。第一分量的路径是把外延性用于 `λ x → sp x ∙ sym (sp' x)`：在每个 `x` 处，两条规格分别给出 `x ∈ˢ b ≡ Q x` 与 `x ∈ˢ b' ≡ Q x`，把第一条与第二条的反向复合，得到 `x ∈ˢ b ≡ x ∈ˢ b'`，外延性正是把它变成 `b ≡ b'`。第二分量由 `Σ≡Prop`{.Agda} 处理；这是合法的，因为 `isPropIsSetOf` 说明任何两个实现者的规格相等。注意论证的形状：类 `Q` 与一个实现者是显式输入，所以结论字面上就是类型 `SetOf Q`{.Agda} 以该实现者为中心可缩。
<!--ja-->
クラス `Q` の実現者 `(b , sp)`{.Agda} が与えられると、収縮は他の任意の実現者 `(b' , sp')`{.Agda} をそれへのパスに写す。第一成分のパスは、外延性を `λ x → sp x ∙ sym (sp' x)` に適用したものである。各 `x` で二つの仕様はそれぞれ `x ∈ˢ b ≡ Q x` と `x ∈ˢ b' ≡ Q x` を与え、第一のパスと第二の逆向きを合成すれば `x ∈ˢ b ≡ x ∈ˢ b'` が得られ、外延性はまさにこれを `b ≡ b'` に変える。第二成分は `Σ≡Prop`{.Agda} で片付ける。`isPropIsSetOf` が任意の二つの実現者の仕様の相等を示すので、これが正当である。引数の形に注意してほしい。クラス `Q` と一つの実現者が明示的な入力であり、結論は文字通り、型 `SetOf Q`{.Agda} がその実現者を中心として可縮であることである。
<!--/-->

```agda
setOf-unique : Extensionality → (Q : S → Ω) → SetOf Q → isContr (SetOf Q)
setOf-unique ext Q (b , sp) = (b , sp) , λ { (b' , sp') →
  Σ≡Prop (isPropIsSetOf Q) (ext (λ x → sp x ∙ sym (sp' x))) }
```

<!--en-->
## The description operator

`isContr`{.Agda} is the host's **unique existence**: it packages a center together with the data contracting every element to that center. So `isContr (SetOf Q)` reads: *there is exactly one set of the `Q`s*, with the center supplying a canonical witness outright. Every existence axiom below takes this form, and the payoff is immediate: given unique existence, "the set such that" is a projection. No separate classical description axiom is needed, because the center of a contraction is already data.
<!--zh-->
## 摹状词算子

`isContr`{.Agda} 是宿主的**唯一存在**：它打包一个中心，连同把每个元素收缩到该中心的数据。因此 `isContr (SetOf Q)` 读作：**恰有一个由 `Q` 者组成的集合**，而中心直接给出一个典范见证。后面的存在性公理都采用这一形式，其好处立即可见：有了唯一存在，「那个满足条件的集合」就是一次投影。不需要另加经典的描述公理，因为收缩的中心本身就是数据。
<!--ja-->
## 確定記述の演算子

`isContr`{.Agda} はホストの**一意存在**である。中心と、すべての要素をその中心へ収縮させるデータを組にしたものである。したがって `isContr (SetOf Q)` は「`Q` なるものからなる集合がちょうど一つ存在する」と読め、中心がそのまま正準な証人を供給する。以降の存在公理はすべてこの形を取り、その見返りはすぐに現れる。一意存在があれば、「条件を満たすあの集合」は射影になる。収縮の中心がすでにデータであるため、別の古典的な記述公理は要らない。
<!--/-->

<!--en-->
The operator `℩` takes a contraction proof of `SetOf Q` and returns its center's first component, an element of `S`: with `isContr A`{.Agda} packaged as a center together with a contraction, `c .fst`{.Agda} is the center, and one more projection reaches the set itself. This is where a classical treatment would invoke a description axiom; here the passage from unique existence to a witness is pure data extraction, and it is why every axiom below is stated with `isContr`{.Agda} rather than as a truncated existence.
<!--zh-->
算子 `℩` 接受 `SetOf Q` 的收缩证明，返回其中心的第一个分量，即 `S` 的一个元素：`isContr A`{.Agda} 打包为一个中心连同收缩，`c .fst`{.Agda} 是中心，再投影一次就到达集合本身。经典处理在这里会调用描述公理；此处从唯一存在到见证的过渡是纯粹的数据提取，这也是下面每条公理都以 `isContr`{.Agda} 而非截断存在陈述的原因。
<!--ja-->
演算子 `℩` は `SetOf Q` の収縮の証拠を受け取り、その中心の第一成分、つまり `S` の要素を返す。`isContr A`{.Agda} は中心と収縮を組にしたものなので、`c .fst`{.Agda} が中心であり、もう一度射影すれば集合そのものに届く。古典的な扱いならここで記述公理を持ち出すところであるが、ここでは一意存在から証人への移行が純粋なデータの取り出しである。以下の公理が截断された存在ではなく `isContr`{.Agda} で述べられているのは、まさにこのためである。
<!--/-->

```agda
℩ : {Q : S → Ω} → isContr (SetOf Q) → S
℩ c = c .fst .fst
```

<!--en-->
The extracted set would be useless without a way to read back what its members are, and that reading is again a projection: `℩-spec c`{.Agda} is the specification carried by the center, that is, the second component of the first component of the contraction. Together the two say: the unique set of the `Q`s exists, and `℩` hands you that set together with the certificate `x ∈ˢ (℩ c) ≡ Q x`{.Agda}. Every derived operation in the next sections consists of applying `℩` to an axiom field and quoting `℩-spec`{.Agda} as its specification.
<!--zh-->
若无法读回该集合的元素是什么，提取出的集合便毫无用处；而这个读法同样是投影：`℩-spec c`{.Agda} 就是中心所携带的规格，即收缩的第一分量的第二分量。两者合起来说：由 `Q` 者组成的唯一集合存在，而 `℩` 把这个集合连同证书 `x ∈ˢ (℩ c) ≡ Q x`{.Agda} 一并交给你。后文每个派生运算都由「把 `℩` 用于某个公理字段」与「引用 `℩-spec`{.Agda} 作为规格」组成。
<!--ja-->
取り出した集合の要素が何であるかを読み戻す手段がなければ、その集合は役に立たない。この読み戻しもまた射影である。`℩-spec c`{.Agda} は中心が担う仕様、すなわち収縮の第一成分の第二成分である。両者を合わせると、`Q` なるものからなる一意な集合が存在し、`℩` はその集合を証書 `x ∈ˢ (℩ c) ≡ Q x`{.Agda} とともに手渡す、となる。以降の派生演算はいずれも、公理のフィールドに `℩` を適用し、`℩-spec`{.Agda} を仕様として引用するだけで構成される。
<!--/-->

```agda
℩-spec : {Q : S → Ω} (c : isContr (SetOf Q)) → IsSetOf Q (℩ c)
℩-spec c = c .fst .snd
```

<!--en-->
## Subsets

One derived relation completes the vocabulary: `a ⊆ˢ b` when every member of `a` is a member of `b`. This is extensionality's defining comparison, read as a truth value rather than as a hypothesis of a theorem. Unlike the axioms, which will return sets, it lives in `Ω`, and it is stated with the universal quantifier of the truth values rather than a host function type. The power-set axiom is phrased with it.
<!--zh-->
## 子集

还需要一个派生关系来补全词汇：`a ⊆ˢ b` 谓 `a` 的每个元素都是 `b` 的元素。这正是外延公理所比较的关系，只不过作为真值而非定理前提来读。与将要返回集合的公理不同，它住在 `Ω` 中，并且用真值的全称量词而非宿主函数类型来陈述。幂集公理将用它表述。
<!--ja-->
## 部分集合

語彙を完成させるために、派生関係がもう一つ必要である。`a ⊆ˢ b` は、`a` の各要素が `b` にも属することを表す。これは外延性が比較する関係を、定理の仮定ではなく真理値として読んだものである。集合を返すこれからの公理と違って `Ω` に住み、ホストの関数型ではなく真理値の全称量化子で述べられる。冪集合の公理は、これを用いて述べられる。
<!--/-->

<!--en-->
The definition uses the universal quantifier `T.∀[ f ]` of the truth values, to conjoin the implications `(x ∈ˢ a) T.⇒ (x ∈ˢ b)` over all `x` in the carrier. Staying inside `Ω` matters: the result is a truth value of the structure, comparable and combinable with the other connectives, whereas a metalevel function type would not be. The Type-valued underlying implication is available too, since each truth value has an underlying type `T.⟨_⟩`, but the definition keeps everything truth-valued.
<!--zh-->
定义使用真值的全称量词 `T.∀[ f ]`，把对所有载体元素 `x` 的蕴涵 `(x ∈ˢ a) T.⇒ (x ∈ˢ b)` 合取起来。留在 `Ω` 内很重要：结果是一个真值，可以与其他联结词比较与组合，而元层的函数类型做不到这一点。Type 值的蕴涵也可用，因为每个真值都有底层类型 `T.⟨_⟩`，但定义把一切都保持为真值。
<!--ja-->
定義は真理値の全称量化子 `T.∀[ f ]` を用いて、台のすべての `x` にわたる含意 `(x ∈ˢ a) T.⇒ (x ∈ˢ b)` を連言する。`Ω` の中に留まることが重要である。結果は構造の真理値であり、他の結合子と比較・結合できる。メタレベルの関数型にはそれができない。Type 値の含意も使える。どの真理値にも基礎型 `T.⟨_⟩` があるからである。しかし定義はすべてを真理値のまま保つ。
<!--/-->

```agda
infix 20 _⊆ˢ_
_⊆ˢ_ : S → S → Ω
a ⊆ˢ b = T.∀[ (λ x → (x ∈ˢ a) T.⇒ (x ∈ˢ b)) ]
```

<!--en-->
The notation `a ⊆ˢ b` will be used inside the power-set axiom and in later arguments. Its precedence is fixed here so formulas containing membership, equality, and subset have an unambiguous reading.
<!--zh-->
记号 `a ⊆ˢ b` 将用于幂集公理及后续论证。这里固定它的优先级，使同时含元素、等词与子集的式子有明确读法。
<!--ja-->
記号 `a ⊆ˢ b` は冪集合の公理と後の議論で用いる。所属、等号、部分集合を同時に含む式が一意に読めるよう、ここで優先順位を定める。
<!--/-->

<!--en-->
## The axioms

Here is the heart of the chapter. Each axiom of ZF is stated once, as a named type, and the records of this chapter list these names as the types of their fields. The axioms group into three kinds. First, the existence axioms: empty set, pairing, union, separation, replacement, power set and infinity, each in the unique-existence form just prepared, so each yields its set through `℩`. Second, the two formula schemas: separation and replacement take a `Formula S 1`{.Agda} or `Formula S 2`{.Agda} and interpret it with the satisfaction relation of the semantics chapter, so the language built in the first-order logic chapters does real work here. The restriction is explicit: these axioms range over encoded first-order formulas, rather than arbitrary host predicates `S → Ω`. Thus every instance used here comes with object-language syntax and is interpreted by the satisfaction relation. Third, extensionality, already named above, and foundation; neither is of the unique-existence form.
<!--zh-->
## 公理

这里是本章的核心。ZF 的每条公理都只陈述一次，写成一个具名类型；本章的各个 record 都把这些名字用作字段的类型。公理分三类。第一类是存在性公理：空集、配对、并、分离、替换、幂集与无穷，全部采取刚准备好的唯一存在形式，因此各自经 `℩` 得到相应的集合。第二类是两条公式模式：分离与替换各收一条 `Formula S 1`{.Agda} 或 `Formula S 2`{.Agda}，并用语义章的满足关系解释它，于是一阶逻辑诸章造出的语言在此真正派上用场。这里的限制是明确的：这些公理量化编码后的一阶公式，而非任意宿主谓词 `S → Ω`。因此每个实例都带有对象语言语法，并由满足关系解释。第三类是上面已经命名的外延性，以及基础公理；两者都不是唯一存在形式。
<!--ja-->
## 公理

ここが本章の中心である。ZF の各公理は名前つきの型として一度だけ述べられ、本章の record はどれも、これらの名前をフィールドの型として使う。公理は三種に分けられる。第一は存在の公理、すなわち空集合、対、和集合、分出、置換、冪集合、無限で、いずれも直前に用意した一意存在の形を取り、それぞれ `℩` を通して集合を得る。第二は二つの論理式のスキーマである。分出と置換は `Formula S 1`{.Agda} または `Formula S 2`{.Agda} を受け取り、意味論の章の充足関係で解釈するので、一階論理の諸章で作られた言語がここで実際の仕事をする。ここでの制限は明示的である。これらの公理が量化するのは符号化された一階論理式であり、任意のホスト述語 `S → Ω` ではない。したがって各実例は対象言語の構文を伴い、充足関係によって解釈される。第三は、上ですでに名前を与えた外延性と、基礎の公理である。どちらも一意存在の形ではない。
<!--/-->

<!--en-->
Foundation is the well-foundedness of the Type-valued membership relation, in the sheafified sense of the preceding chapter on accessibility. The type `Sheafified.WellFounded♯ _∈ᵗ_ ℓ` says that every element is accessible, where accessibility is also closed under gluing along irrefutable propositions at level `ℓ`. This supports induction along membership into null propositions and recursion into sheaves, and it excludes infinite descending chains. A later section explains why this axiom alone is stated at the meta level while the others live inside the structure.
<!--zh-->
基础公理是 Type 值成员关系的良基性，取前面可及性一章的层化意义。类型 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ` 说每个元素都是可及的，而可及性还对沿等级 `ℓ` 上不可反驳命题的粘合封闭。这支持沿成员关系向零化命题的归纳与向[层]{.term-ref #sheaf}的递归，并排除无穷下降链。后面一节解释为何唯独这条公理陈述在元层面，而其余公理住在结构内部。
<!--ja-->
基礎の公理は、先立つ到達可能性の章の層化された意味での、Type 値の所属関係の整礎性である。型 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ` は、どの要素も到達可能であり、その到達可能性がレベル `ℓ` の反論不能な命題に沿った貼り合わせにも閉じていることを述べる。これは所属に沿った零化命題への帰納と層への再帰を可能にし、無限降下列を排除する。なぜこの公理だけがメタレベルで述べられ、他が構造の内部に住むのかは、後の節で説明する。
<!--/-->

```agda
Foundation : Type (ℓ-suc ℓ)
Foundation = Sheafified.WellFounded♯ _∈ᵗ_ ℓ
```

<!--en-->
The remaining axioms each assert `isContr (SetOf Q)` for a class `Q`, and reading each class back into words recovers the textbook statements. Nothing realizes `⊥`, so the empty set is the unique set realizing the constantly-false class. The pair of `a` and `b` realizes the class of sets structurally equal to `a` or to `b`, joined by the disjunction `T.∨`{.Agda} of the truth values.
<!--zh-->
其余公理各自对某个类 `Q` 断言 `isContr (SetOf Q)`；把每个类读回自然语言，教科书的陈述一一重现。没有谁实现 `⊥`，所以空集就是实现恒假类的唯一集合。`a` 与 `b` 的配对实现「与 `a` 结构相等或与 `b` 结构相等」的类，用真值的析取 `T.∨`{.Agda} 连接。
<!--ja-->
残りの公理はそれぞれ、あるクラス `Q` に対して `isContr (SetOf Q)` を主張する。それぞれのクラスを自然言語に読み戻すと、教科書の言明がそのまま現れる。`⊥` を実現するものはないので、空集合とは恒偽のクラスを実現する一意な集合である。`a` と `b` の対は、「`a` と構造的に等しいか `b` と構造的に等しい」というクラスを実現し、真理値の選言 `T.∨`{.Agda} で結ばれる。
<!--/-->

```agda
EmptySet : Type (ℓ-suc (ℓ-suc ℓ))
EmptySet = isContr (SetOf (λ _ → T.⊥))

Pairing : Type (ℓ-suc (ℓ-suc ℓ))
Pairing = (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) T.∨ (x ≈ˢ b)))
```

<!--en-->
The union of `a` realizes the class of sets `x` that are members of some member `y` of `a`, conjoined by `T.∧`{.Agda} and existentially gathered by `T.∃[ f ]`{.Agda}. Separation, the first formula-consuming axiom, keeps exactly those members `x` of `a` satisfying `φ`: the class is the conjunction of membership in `a` with the satisfaction of `φ` at the one-element environment `x ∷ []`, whose single entry fills the only free-variable slot of a `Formula S 1`.
<!--zh-->
`a` 的并实现那些 `x`：存在 `a` 的元素 `y` 使 `x` 属于 `y`，用 `T.∧`{.Agda} 合取、`T.∃[ f ]`{.Agda} 存在聚合。分离是第一条消费公式的公理，恰好留下 `a` 中满足 `φ` 的元素 `x`：该类是「属于 `a`」与「`φ` 在单元素环境 `x ∷ []` 下满足」的合取，这个环境的唯一一项填入 `Formula S 1` 唯一的自由变元槽。
<!--ja-->
`a` の和集合は、「`a` のある要素 `y` に属する」という形の `x` のクラスを実現し、`T.∧`{.Agda} で連言し、`T.∃[ f ]`{.Agda} で存在的に集める。分出は最初の論理式を受け取る公理で、`a` の要素のうち `φ` を満たすものをちょうど残す。クラスは「`a` への所属」と「論理式 `φ` が一要素の環境 `x ∷ []` で充足されること」の連言であり、この環境の唯一の項が `Formula S 1` の唯一の自由変数の枠を埋める。
<!--/-->

```agda
Union : Type (ℓ-suc (ℓ-suc ℓ))
Union = (a : S) → isContr (SetOf (λ x → T.∃[ (λ y → (y ∈ˢ a) T.∧ (x ∈ˢ y)) ]))

Separation : Type (ℓ-suc (ℓ-suc ℓ))
Separation = (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)))
```

<!--en-->
Separation also has a restricted form. The record of ZF does not use it, but the ledger records at the end of the chapter do. Besides the set and the formula, `SeparationΔ₀`{.Agda} takes a proof that the formula belongs to the class `Δ₀`{.Agda}, so every quantifier of the condition is bounded. Its conclusion is that of full separation.
<!--zh-->
分离还有一种受限形式。ZF 的 record 不用它，本章末尾的账目 record 则要用。除了集合与公式，`SeparationΔ₀`{.Agda} 还要一个证明，说明该公式属于 `Δ₀`{.Agda} 类，所以条件中的每个量词都是有界的。它的结论与完整的分离相同。
<!--ja-->
分出には制限された形もある。ZF の record はそれを使わないが、本章の最後の帳簿の record が使う。`SeparationΔ₀`{.Agda} は集合と論理式に加えて、その論理式が `Δ₀`{.Agda} に属する証明を受け取るので、条件の量化子はすべて有界である。結論は完全な分出と同じである。
<!--/-->

```agda
SeparationΔ₀ : Type (ℓ-suc (ℓ-suc ℓ))
SeparationΔ₀ = (a : S) (φ : Formula S 1) → Δ₀ φ
             → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)))
```

<!--en-->
Replacement is the longest axiom and carries a hypothesis of its own: the formula must be functional on the given set. Functionality is a unique existence, and in the truth values it is stated as existence together with uniqueness.

**Definition** (`∃!ˢ`{.Agda}) A family `f : S → Ω`{.Agda} holds of exactly one element, `∃!ˢ f`{.Agda}, read "there is exactly one", when its existential holds and any two elements of which it holds are equal in the structure, `y ≈ˢ z`{.Agda}.
<!--zh-->
替换是最长的公理，并自带一个前提：公式在给定的集合上必须是函数性的。函数性是一种唯一存在，在真值中它被陈述为存在连同唯一。

**定义** (`∃!ˢ`{.Agda}) 族 `f : S → Ω`{.Agda} 恰在一个元素处成立，记作 `∃!ˢ f`{.Agda}，读作「恰有一个」，是说它的存在量化成立，并且它在其处成立的任意两个元素在结构中相等，即 `y ≈ˢ z`{.Agda}。
<!--ja-->
置換は最も長い公理で、それ自身の仮定を一つ持つ。論理式が与えられた集合の上で関数的でなければならない、という仮定である。関数性は一意存在の一種であり、真理値の中では存在と一意性の組として述べられる。

**定義** (`∃!ˢ`{.Agda}) 族 `f : S → Ω`{.Agda} がちょうど一つの元で成り立つこと `∃!ˢ f`{.Agda} は「ちょうど一つ存在する」と読み、その存在量化が成り立ち、それが成り立つ任意の二つの元が構造の中で等しい、つまり `y ≈ˢ z`{.Agda} であることをいう。
<!--/-->

```agda
∃!ˢ : (S → Ω) → Ω
∃!ˢ f = T.∃[ f ] T.∧ T.∀[ (λ y → T.∀[ (λ z → f y T.∧ f z T.⇒ (y ≈ˢ z)) ]) ]
```

<!--en-->
The axiom takes a `Formula S 2`, whose two free-variable slots are read in the order given by the environment `y ∷ x ∷ []`: first the output value, then the input. The hypothesis is one truth value, which says that `φ` is *functional on `a`*: for every member `x` of `a` there is exactly one `y` satisfying `φ`. Under that hypothesis the axiom asserts unique existence of the image, the set of `y` that stand in the relation `φ` to some member of `a`, and the image is given as data, like every other set of this chapter. Note what it does not assert: without the functionality hypothesis the axiom makes no claim at all, mirroring the classical restriction of replacement to functional formulas.
<!--zh-->
这条公理取 `Formula S 2`，其两个自由变元槽按环境 `y ∷ x ∷ []` 的次序读：先是输出值，再是输入。前提是一个真值，它说 `φ` 在 `a` 上是**函数性**的：对 `a` 的每个元素 `x`，恰有一个 `y` 满足 `φ`。在该前提之下，公理断言像集的唯一存在，即与 `a` 的某个元素处于关系 `φ` 的那些 `y` 组成的集合；与本章的其他集合一样，像集作为数据给出。注意它不断言什么：没有函数性前提时，公理不作任何断言，这与经典处理中替换公理限于函数性公式的限制一致。
<!--ja-->
この公理は `Formula S 2` を受け取り、その二つの自由変数の枠は環境 `y ∷ x ∷ []` の順で読まれる。まず出力の値、次に入力である。仮定は一つの真理値であり、`φ` が `a` の上で**関数的**であること、つまり `a` の各要素 `x` に対して `φ` を満たす `y` がちょうど一つあることを述べる。この仮定の下で、公理は像の一意存在、すなわち `a` のある要素と関係 `φ` に立つ `y` 全体の集合を主張し、本章の他の集合と同じく、像はデータとして与えられる。何を主張しないかにも注意してほしい。関数性の仮定がなければ、この公理は何も主張しない。これは、古典的な扱いで置換公理が関数的な論理式に限られることと対応している。
<!--/-->

```agda
Replacement : Type (ℓ-suc (ℓ-suc ℓ))
Replacement = (a : S) (φ : Formula S 2)
            → T.⟨ T.∀[ (λ x → (x ∈ˢ a) T.⇒ ∃!ˢ (λ y → (y ∷ x ∷ []) ⊨ φ)) ] ⟩
            → isContr (SetOf (λ y → T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨ φ)) ]))
```

<!--en-->
A proof of replacement in a concrete [model]{.term-ref #model} usually starts from the functional relation as data: for each member `x` of `a`, a contractible type of values. Where unique witnesses can be extracted, the hypothesis of the axiom yields such data, so a proof in this data form proves the axiom.

**Lemma** (`replacement-from-data`{.Agda}) Suppose that the truth-value object over the carrier extracts unique witnesses (`Extracts`{.Agda}) and that equality in the truth values gives paths. Then replacement with the values given as data implies the axiom of replacement.
<!--zh-->
在具体[模型]{.term-ref #model}中证明替换，通常从作为数据的函数关系出发：对 `a` 的每个元素 `x`，给出由其值组成的可缩类型。在能提取唯一见证的地方，公理的前提就给出这样的数据，所以以这种数据形式给出的证明就证明了公理。

**引理** (`replacement-from-data`{.Agda}) 设载体上的真值对象能提取唯一的见证 (`Extracts`{.Agda})，且真值中的相等给出路径。那么值作为数据给出的替换蕴涵替换公理。
<!--ja-->
具体的な[モデル]{.term-ref #model}で置換を証明するときは、たいてい関数的な関係をデータとして出発する。`a` の各要素 `x` に対して、値の可縮な型を与えるのである。一意な証人を取り出せるところでは、公理の仮定がそのようなデータを与えるので、このデータの形での証明が公理を証明する。

**補題** (`replacement-from-data`{.Agda}) 台の上の真理値対象が一意な証人を取り出せ (`Extracts`{.Agda})、真理値での相等がパスを与えるとする。このとき、値をデータとして与える置換は置換公理を導く。
<!--/-->

```agda
replacement-from-data : Extracts (𝒯 S) → ({x y : S} → T.⟨ x ≈ˢ y ⟩ → x ≡ y)
  → ((a : S) (φ : Formula S 2)
     → ((x : S) → T.⟨ x ∈ˢ a ⟩ → isContr (Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩))
     → isContr (SetOf (λ y → T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨ φ)) ])))
  → Replacement
```

<!--en-->
**Proof** Fix `a`{.Agda}, `φ`{.Agda} and the hypothesis `h`{.Agda}, and apply the data form `rep`{.Agda} to them. It remains to give, at each member `x`{.Agda} of `a`{.Agda}, a contractible type of values. Its centre is a value `w`{.Agda}, and every other value `v`{.Agda} equals `w`{.Agda} by `same`{.Agda}; the proofs that they are values are equal because they prove one truth value.
<!--zh-->
**证明** 固定 `a`{.Agda}、`φ`{.Agda} 与前提 `h`{.Agda}，把数据形式 `rep`{.Agda} 用于它们。剩下的是在 `a`{.Agda} 的每个元素 `x`{.Agda} 处给出由值组成的可缩类型。它的中心是一个值 `w`{.Agda}，其他每个值 `v`{.Agda} 由 `same`{.Agda} 等于 `w`{.Agda}；说明它们是值的证明相等，因为它们证明的是同一个真值。
<!--ja-->
**証明** `a`{.Agda}、`φ`{.Agda}、仮定 `h`{.Agda} を固定し、データの形 `rep`{.Agda} をそれらに適用する。残るのは、`a`{.Agda} の各要素 `x`{.Agda} で値の可縮な型を与えることである。その中心は値 `w`{.Agda} であり、他のどの値 `v`{.Agda} も `same`{.Agda} によって `w`{.Agda} に等しい。それらが値であることの証明は、同じ真理値を証明するので等しい。
<!--/-->

```agda
replacement-from-data e r rep a φ h = rep a φ unique
  where
  unique : (x : S) → T.⟨ x ∈ˢ a ⟩ → isContr (Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩)
  unique x m = w , λ v → Σ≡Prop (λ y → T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩isProp) (same (w .fst) (v .fst) (w .snd) (v .snd))
    where
```

<!--en-->
At the member `x`{.Agda}, the hypothesis gives `u`{.Agda}, the unique existence of the values of `x`{.Agda}. Its second half, carried to paths by `r`{.Agda}, says that two values are equal in the carrier. With this uniqueness, `e`{.Agda} extracts a value `w`{.Agda} from its first half.
<!--zh-->
在元素 `x`{.Agda} 处，前提给出 `u`{.Agda}，即 `x`{.Agda} 的值的唯一存在。它的后一半经 `r`{.Agda} 变为路径，说明两个值在载体中相等。有了这个唯一性，`e`{.Agda} 就从它的前一半提取出一个值 `w`{.Agda}。
<!--ja-->
要素 `x`{.Agda} で、仮定は `u`{.Agda}、すなわち `x`{.Agda} の値の一意存在を与える。その後半を `r`{.Agda} でパスに移すと、二つの値が台の中で等しいことがわかる。この一意性とともに、`e`{.Agda} がその前半から値 `w`{.Agda} を取り出す。
<!--/-->

```agda
    u : T.⟨ ∃!ˢ (λ y → (y ∷ x ∷ []) ⊨ φ) ⟩
    u = T.⇒-elim (T.∀-elim h x) m
    same : (y z : S) → T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩ → T.⟨ (z ∷ x ∷ []) ⊨ φ ⟩ → y ≡ z
    same y z p q = r (T.⇒-elim (T.∀-elim (T.∀-elim (T.∧-snd u) y) z) (T.∧-in p q))
```

<!--en-->
The extracted value is the centre.
<!--zh-->
提取出的值就是中心。
<!--ja-->
取り出した値が中心である。
<!--/-->

```agda
    w : Σ[ y ∶ S ] T.⟨ (y ∷ x ∷ []) ⊨ φ ⟩
    w = e (λ y → (y ∷ x ∷ []) ⊨ φ) same (T.∧-fst u)
```

<!--en-->
The power set of `a` realizes the class of subsets of `a`, using the derived relation `⊆ˢ` of the previous section.
<!--zh-->
`a` 的幂集实现由 `a` 的子集组成的类，用的是上一节的派生关系 `⊆ˢ`。
<!--ja-->
`a` の冪集合は `a` の部分集合のクラスを実現し、前節の派生関係 `⊆ˢ` を用いる。
<!--/-->

```agda
PowerSet : Type (ℓ-suc (ℓ-suc ℓ))
PowerSet = (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
```

<!--en-->
## Infinity

One axiom remains, the one that forces a genuinely infinite set into existence. The **[numerals]{.term-intro #numeral}** are the von Neumann naturals: `∅`, `∅ ⁺`, `(∅ ⁺) ⁺`, and so on. The axiom is stated about a chain `numeral : ℕ → S` given as data. The record will take the chain as a field, pinned down by two propositional equations phrased in raw membership and equality: the zeroth numeral has no members, and the members of a successor numeral are exactly the previous numeral and its members. By extensionality the two equations yield precisely `numeral zero ≡ ∅` and `numeral (suc n) ≡ numeral n ⁺`, so this is exactly as strong as defining the chain outright. What is gained is latitude: the equations never mention the empty set that the record derives, so a concrete [model]{.term-ref #model} may present the chain in whatever form is most convenient to compute with on its carrier and discharge them without ever unfolding the description operator.
<!--zh-->
## 无穷

只剩无穷公理，它要求一个真正无穷的集合存在。**[数码]{.term-intro #numeral}**是冯·诺伊曼自然数：`∅`、`∅ ⁺`、`(∅ ⁺) ⁺`，如此继续。这条公理针对作为数据给出的数码链 `numeral : ℕ → S` 陈述。record 将把数码链作为字段，并用两条以裸元素与裸等词表述的命题方程确定它：第零个数码没有元素，后继数码的元素恰是前一个数码及其元素。由外延公理，这两条方程分别给出 `numeral zero ≡ ∅` 与 `numeral (suc n) ≡ numeral n ⁺`，所以其强度与直接定义数码链相同。方程不提及 record 派生出的空集，因此具体[模型]{.term-ref #model}可以采用最便于载体计算的数码链定义，并在证明方程时避免展开摹状词算子。
<!--ja-->
## 無限

残る公理は一つ、真に無限な集合の存在を強制するものである。**[数項]{.term-intro #numeral}**とはフォン・ノイマンの自然数、すなわち `∅`、`∅ ⁺`、`(∅ ⁺) ⁺`、… のことである。この公理は、データとして与えられた列 `numeral : ℕ → S` について述べられる。record はこの列をフィールドとして受け取り、生の所属と等号で述べた二つの命題的等式で固定する。第零の数項は要素をひとつももたず、後者の数項の要素はちょうど直前の数項とその要素である。外延性により、この二つの等式からそれぞれ `numeral zero ≡ ∅` と `numeral (suc n) ≡ numeral n ⁺` が正確に得られるので、列を直接定義するのとちょうど同じ強さである。得られるのは自由度である。等式は record が導く空集合をまったく言及しないため、具体的な[モデル]{.term-ref #model}は台の上で計算に最も都合のよい形で列を提示し、確定記述の演算子を一切展開せずに等式を満たせる。
<!--/-->

<!--en-->
The three types of this section take the chain as their argument, named `numeral` as the field will be, so each reads exactly as it will inside the record. Indexing by the host's natural numbers is explicit data. The zero case `NumeralZero`{.Agda} is a negative condition: any inhabitant `z` of the Type-valued membership `z ∈ˢ numeral zero` yields a contradiction, witnessed in the empty host type `⊥₀`. Note the reading: `∈ˢ` returns a truth value in `Ω`, `T.⟨_⟩` takes its underlying type, and from an inhabitant of that type the condition derives absurdity. This says the zeroth numeral has no members, without mentioning the derived empty set.
<!--zh-->
本节的三个类型都以数码链为参数，并像字段那样把它命名为 `numeral`，所以每个类型读起来都与它在 record 中的样子完全一样。用宿主自然数作索引是显式数据。零的情形 `NumeralZero`{.Agda} 是否定条件：`z ∈ˢ numeral zero` 这个 Type 值成员关系的任何居民都导出矛盾，见证落在空宿主类型 `⊥₀` 中。注意读法：`∈ˢ` 返回 `Ω` 中的真值，`T.⟨_⟩` 取其底层类型，从该类型的居民出发，条件导出荒谬。这说明第零个数码没有元素，却完全未提及派生的空集。
<!--ja-->
この節の三つの型は列を引数にとり、フィールドと同じく `numeral` と名づけるので、どれも record の中に置かれたときとまったく同じに読める。ホストの自然数による添字付けは明示的なデータである。零の場合 `NumeralZero`{.Agda} は否定の条件である。Type 値の所属 `z ∈ˢ numeral zero` の任意の inhabitant は矛盾を導き、その証拠は空のホスト型 `⊥₀` に落ちる。読み方に注意してほしい。`∈ˢ` は `Ω` の真理値を返し、`T.⟨_⟩` がその基礎型を取り、その型の inhabitant から条件は荒謬を導く。これは第零の数項が要素をもたないことを述べるものであり、派生した空集合には一言も触れない。
<!--/-->

```agda
NumeralZero : (ℕ → S) → Type (ℓ-suc ℓ)
NumeralZero numeral = (z : S) → T.⟨ z ∈ˢ numeral zero ⟩ → ⊥₀
```

<!--en-->
The successor case `NumeralSuc`{.Agda} is a pair of implications between underlying types of truth values. The first says a member `z` of `numeral (suc n)` is a member of `numeral n` or structurally equal to it, the disjunction being `T.∨`{.Agda} of the truth values; the second says every such member of the previous numeral, or thing equal to it, is a member of the successor. Together the two directions say the members of a successor numeral are exactly the previous numeral together with its members, which is exactly the von Neumann step, stated only with `∈ˢ` and `≈ˢ`.
<!--zh-->
后继情形 `NumeralSuc`{.Agda} 是一对蕴涵，两端都是真值的底层类型。第一条说 `numeral (suc n)` 的元素 `z` 属于 `numeral n` 或与之结构相等，析取使用真值的 `T.∨`{.Agda}；第二条说前一个数码的每个这样的元素、以及与之相等者，都属于后继。两个方向合起来说：后继数码的元素恰是前一个数码连同其元素，这正是冯·诺伊曼步骤，仅用 `∈ˢ` 与 `≈ˢ` 陈述。
<!--ja-->
後者の場合 `NumeralSuc`{.Agda} は二つの含意の組で、どちらも真理値の基礎型の間の含意である。第一は、`numeral (suc n)` の要素 `z` が `numeral n` の要素であるか、それと構造的に等しいことを述べ、選言には真理値の `T.∨`{.Agda} を用いる。第二は、直前の数項のそのような要素、およびそれと等しいものが、後者の要素であることを述べる。両方向を合わせると、後者の数項の要素はちょうど直前の数項とその要素であり、これがまさにフォン・ノイマンの一歩で、`∈ˢ` と `≈ˢ` だけで述べられている。
<!--/-->

```agda
NumeralSuc : (ℕ → S) → Type (ℓ-suc ℓ)
NumeralSuc numeral = (n : ℕ) (z : S)
                   → (T.⟨ z ∈ˢ numeral (suc n) ⟩ → T.⟨ (z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n) ⟩)
                   × (T.⟨ (z ∈ˢ numeral n) T.∨ (z ≈ˢ numeral n) ⟩ → T.⟨ z ∈ˢ numeral (suc n) ⟩)
```

<!--en-->
The **axiom of infinity** `Infinity`{.Agda} says that the class of objects *equal to some numeral* is a set. The class is an existential over the natural numbers, not over the carrier, so it uses the truth-value object of `𝒯` over the natural numbers: `N.∃[ f ]` takes the existential of the family of truth values `x ≈ˢ numeral (lower n)`. The family `𝒯` gives objects over carriers in `Type (ℓ-suc ℓ)`, but `ℕ` lives at `Type ℓ-zero`; `Lift {ℓ-zero} {ℓ-suc ℓ} ℕ` raises it to the level of the carrier, and `lower` recovers the plain index to feed to `numeral`. This is a level adjustment, not a mathematical change: the lifted type carries exactly the same elements. Since the class is exactly the class of numerals, the set that the axiom provides is characterized in both directions: every numeral belongs to it, and every member is equal to a numeral.
<!--zh-->
**无穷公理** `Infinity`{.Agda} 说：由**与某个数码相等**的对象组成的类是集合。这个类是对自然数而非对载体的存在量化，所以用到 `𝒯` 在自然数上的真值对象：`N.∃[ f ]` 取真值族 `x ≈ˢ numeral (lower n)` 的存在量化。族 `𝒯` 给出的是 `Type (ℓ-suc ℓ)` 中载体上的对象，而 `ℕ` 住在 `Type ℓ-zero`；`Lift {ℓ-zero} {ℓ-suc ℓ} ℕ` 把它提升到载体的等级，`lower` 取回普通索引交给 `numeral`。这是等级的调整，不是数学内容的改变：被提升的类型恰有同样的元素。由于这个类恰是数码组成的类，公理提供的集合得到双向刻画：每个数码都属于它，而它的每个元素都与某个数码相等。
<!--ja-->
**無限公理** `Infinity`{.Agda} は、**ある数項と等しい**対象からなるクラスが集合であると述べる。このクラスは台ではなく自然数の上の存在量化なので、`𝒯` の自然数の上の真理値対象を使う。`N.∃[ f ]` は真理値の族 `x ≈ˢ numeral (lower n)` の存在量化を取る。族 `𝒯` が与えるのは `Type (ℓ-suc ℓ)` の台の上の対象であるが、`ℕ` は `Type ℓ-zero` に住む。そこで `Lift {ℓ-zero} {ℓ-suc ℓ} ℕ` が台のレベルへ持ち上げ、`lower` が普通の添字を取り戻して `numeral` に渡す。これは宇宙レベルの調整であって数学的な変更ではない。lift された型はまったく同じ要素を持つ。このクラスはちょうど数項のクラスなので、公理が与える集合は双方向に特徴づけられる。すべての数項がそこに属し、そのすべての要素はある数項と等しい。
<!--/-->

```agda
Infinity : (ℕ → S) → Type (ℓ-suc (ℓ-suc ℓ))
Infinity numeral = isContr (SetOf (λ x → N.∃[ (λ n → x ≈ˢ numeral (lower n)) ]))
```

<!--en-->
## The axioms, as a record

A [model]{.term-intro #model} of ZF is a record whose fields supply the named axioms. It lives in `Type (ℓ-suc (ℓ-suc ℓ))` because the axioms quantify over all of `S`. The record states nothing new: each field has the type of the axiom it supplies, so the record reads as the list of the axioms just stated. The list opens with extensionality, foundation and the empty set.
<!--zh-->
## 公理，作为 record

ZF [模型]{.term-intro #model}是一个 record，其字段提供这些具名公理。由于公理量化了整个 `S`，它住在 `Type (ℓ-suc (ℓ-suc ℓ))`。这个 record 不陈述任何新内容：每个字段的类型就是它所提供的公理，所以 record 读起来就是刚才陈述的公理清单。清单以外延性、基础公理与空集开头。
<!--ja-->
## record としての ZF 公理

ZF の[モデル]{.term-intro #model}とは、名前つきの公理をフィールドが与える record である。公理は `S` 全体を量化するので、この record は `Type (ℓ-suc (ℓ-suc ℓ))` に住む。この record は新しいことを何も述べない。各フィールドの型はそれが与える公理そのものであり、record はいま述べた公理のリストとして読める。リストは外延性、基礎の公理、空集合から始まる。
<!--/-->

```agda
record isZFModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional    : Extensionality
    foundation     : Foundation
    hasEmpty       : EmptySet
```

<!--en-->
The axioms that build sets from given ones follow: pairing, union, the two formula schemas of separation and replacement, and the power set.
<!--zh-->
接着是由给定集合构造集合的公理：配对、并、分离与替换这两条公式模式，以及幂集。
<!--ja-->
続いて、与えられた集合から集合を作る公理が並ぶ。対、和集合、分出と置換という二つの論理式のスキーマ、そして冪集合である。
<!--/-->

```agda
    hasPair        : Pairing
    hasUnion       : Union
    hasSeparation  : Separation
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
Infinity closes the list. The chain of numerals is a field of its own, and the types of the last three fields take it as their argument. A field of a record may depend on earlier fields, so the two equations and the axiom of infinity speak about the chain that this very model supplies.
<!--zh-->
无穷公理结束这份清单。数码链本身是一个字段，最后三个字段的类型都以它为参数。record 的字段可以依赖较早的字段，所以两条方程与无穷公理谈论的正是这个模型自己提供的数码链。
<!--ja-->
無限公理がリストを締めくくる。数項の列はそれ自身一つのフィールドであり、最後の三つのフィールドの型はそれを引数にとる。record のフィールドは前のフィールドに依存できるので、二つの等式と無限公理は、このモデル自身が与える列について語る。
<!--/-->

```agda
    numeral        : ℕ → S
    numeral-zero   : NumeralZero numeral
    numeral-suc    : NumeralSuc numeral
    hasInfinity    : Infinity numeral
```

<!--en-->
## Why foundation lives at the meta level

Every other axiom speaks either the object language or plain membership; foundation alone reaches for a notion of well-foundedness of the host, the type `Sheafified.WellFounded♯ _∈ᵗ_ ℓ`. The classical reason is that **no first-order sentence expresses external well-foundedness**: by the **compactness theorem** of classical model theory, any sentence true in exactly the well-founded structures would also hold in a structure carrying an infinite descending ∈-chain, since every finite fragment of the extended theory (a fresh constant chain $a_{n+1} \in a_n$) holds in some structure. The book tells this argument but does not depend on it, and compactness is not developed here. The practical reason, visible in the type `WellFounded♯` itself, is what this interface buys. Its accessibility type `Acc♯` is ordinary accessibility that is also closed under gluing along irrefutable propositions at level `ℓ`, and ordinary accessibility maps into it (`fromAcc`). Well-foundedness as explicit data then supports induction along membership into null propositions, recursion into families of sheaves, and `no-descent`, which says that no function `f : ℕ → S` has `f (suc n) ∈ᵗ f n` for every `n`, so the host sees no infinite descending chain. What is surrendered is twofold: induction and recursion are restricted to null propositions and sheaves rather than arbitrary targets, and the condition is still not visible to first-order formulas; this chapter makes no claim about how much that matters beyond what is proved below.

## The derived operations

Now `℩` turns each unique existence into an operation, and `℩-spec`{.Agda} turns it into its specification; every specification below is literally one projection. The union of a pair gives binary union, and binary union gives the **successor** `a ⁺ = a ∪ {a}` (the pair of `a` with itself is the [singleton]{.term-ref #singleton}): this is von Neumann's step from one set to the next, the step that the equations of the numeral chain describe.
<!--zh-->
## 基础公理为何置于元层面

其余公理说的要么是对象语言，要么是单纯的成员关系；唯独基础公理要借助宿主的良基概念，即类型 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ`。经典理由是：**没有任何一阶句子能表达外部良基性**。由经典模型论的**紧致性定理**，一个恰好在良基结构中成立的句子，也会在带有无穷下降 ∈-链的结构中成立，因为扩充理论 (新常元链 $a_{n+1} \in a_n$) 的每个有限片段都在某个结构中成立。本书讲述这个论证但不依赖它，紧致性也不在本书展开。实践理由直接写在类型 `WellFounded♯` 里。它所用的可及性 `Acc♯` 是通常的可及性，外加对沿等级 `ℓ` 上不可反驳命题的粘合封闭，而通常的可及性可以映入其中 (`fromAcc`)。良基性作为显式数据，支持沿成员关系向零化命题的归纳、向[层]{.term-ref #sheaf}族的递归，以及 `no-descent`：不存在对每个 `n` 都满足 `f (suc n) ∈ᵗ f n` 的函数 `f : ℕ → S`，即宿主看不到无穷下降链。付出的代价有两处：归纳与递归只能以零化命题和[层]{.term-ref #sheaf}为目标，而不能以任意类型为目标；这个条件仍不被一阶公式看见。除了下文证明的内容之外，本章不对这损失有多大作任何断言。

## 派生运算

现在用 `℩` 把每个唯一存在实现为运算，并用 `℩-spec`{.Agda} 给出规格；下面每条规格都是一次投影。配对之并给出二元并，二元并又给出**后继** `a ⁺ = a ∪ {a}` (`a` 与自身的配对即[单元素集]{.term-ref #singleton})：这是从一个集合到下一个集合的冯·诺伊曼后继步骤，也是数码链的方程所描述的那一步。
<!--ja-->
## 基礎の公理をメタレベルに置く理由

他の公理はいずれも対象言語か単純な所属で語るが、基礎の公理だけはホストの整礎性の概念、すなわち型 `Sheafified.WellFounded♯ _∈ᵗ_ ℓ` に頼る。古典的な理由は、**外部の整礎性を表現する一階の文は存在しない**ことである。古典的モデル理論の**コンパクト性定理**により、ちょうど整礎な構造で成り立つ文は、無限降下の ∈-列をもつ構造でも成り立つ。拡張された理論 (新しい定数の列 $a_{n+1} \in a_n$) の各有限断片はそれぞれある構造で成り立つからである。本書はこの議論を語るが、これに依存せず、コンパクト性も展開しない。実用的な理由は型 `WellFounded♯` そのものに見える。そこで使う到達可能性 `Acc♯` は、通常の到達可能性に、レベル `ℓ` の反論不能な命題に沿った貼り合わせへの閉性を加えたものであり、通常の到達可能性はそこへ写せる (`fromAcc`)。整礎性を明示的なデータとして持てば、所属に沿った零化命題への帰納、層の族への再帰、そして `no-descent` が使える。`no-descent` は、すべての `n` について `f (suc n) ∈ᵗ f n` となる関数 `f : ℕ → S` が存在しないことを述べ、ホストからは無限降下列が見えない。代償は二つある。帰納と再帰の行き先が任意の型ではなく零化命題と層に限られること、そしてこの条件が一階の論理式からは見えないままであることである。その損失がどの程度重要かについて、本章は以下で証明する範囲を超えて何も主張しない。

## 公理から得られる演算

いまや `℩` がそれぞれの一意存在を演算に変え、`℩-spec`{.Agda} がそれを仕様に変える。以下の仕様はすべて文字通り一つの射影である。対の和集合が二項の和集合を与え、二項の和集合から**後者** `a ⁺ = a ∪ {a}` が得られる (`a` と自分自身の対が[一元集合]{.term-ref #singleton}である)。これは一つの集合から次の集合へ進むフォン・ノイマンの一歩であり、数項の列の等式が記述する一歩である。
<!--/-->

<!--en-->
Inside the record, each field becomes an operation by applying `℩` to it. The empty set is `℩ hasEmpty`, and the pairing operation `pair a b` applies `℩` to the pairing certificate at the specific `a` and `b`. Each such application is justified because the fields provide `isContr (SetOf _)`, which is precisely the input type of `℩`. The specification `pair-spec` is not a new proof at all: it quotes `℩-spec` at the same field, and its statement is exactly the realization assertion, that `x ∈ˢ pair a b` equals the disjunction `(x ≈ˢ a) T.∨ (x ≈ˢ b)` for every `x`.
<!--zh-->
在 record 内部，每个字段通过应用 `℩` 变成运算。空集就是 `℩ hasEmpty`，配对运算 `pair a b` 把 `℩` 用于特定 `a`、`b` 处的配对证书。每个应用都是合法的，因为字段提供 `isContr (SetOf _)`，恰是 `℩` 的输入类型。规格 `pair-spec` 完全不是新证明：它在同一字段上引用 `℩-spec`，其陈述恰是实现断言，即对每个 `x`，`x ∈ˢ pair a b` 等于析取 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`。
<!--ja-->
record の中では、各フィールドに `℩` を適用することで演算が得られる。空集合は `℩ hasEmpty` であり、対の演算 `pair a b` は、具体的な `a` と `b` における対の証拠に `℩` を適用する。どの適用も正当である。フィールドが `isContr (SetOf _)` を提供し、それがちょうど `℩` の入力型だからである。仕様 `pair-spec` はまったく新しい証明ではなく、同じフィールドで `℩-spec` を引用したものである。その主張は実現の主張そのまま、すなわちすべての `x` について `x ∈ˢ pair a b` が選言 `(x ≈ˢ a) T.∨ (x ≈ˢ b)` に等しいことである。
<!--/-->

```agda
  ∅ : S
  ∅ = ℩ hasEmpty

  pair : S → S → S
  pair a b = ℩ (hasPair a b)

  pair-spec : ∀ a b → IsSetOf (λ x → (x ≈ˢ a) T.∨ (x ≈ˢ b)) (pair a b)
```

<!--en-->
The union operation `⋃ a` extracts the union certificate of `a`, and binary union is defined from it: `a ∪ b` is the union of the pair `pair a b`, which is exactly the set whose members are the members of `a` together with the members of `b`. No separate axiom is spent on binary union; it is a composite of pairing and union. Note the definition's direction: `∪` is built from `⋃` applied to a pair, not the reverse.
<!--zh-->
并运算 `⋃ a` 提取 `a` 的并证书，而二元并由它定义：`a ∪ b` 是配对 `pair a b` 的并，恰是「元素为 `a` 的元素与 `b` 的元素之全体」的集合。二元并不另外花费公理，它是配对与并的复合。注意定义的方向：`∪` 是由 `⋃` 作用于配对而构造，而不是相反。
<!--ja-->
和集合の演算 `⋃ a` は `a` の和の証拠を取り出し、二項の和集合はそれから定義される。`a ∪ b` は対 `pair a b` の和集合であり、その要素は `a` の要素と `b` の要素の全体にほかならない。二項の和集合に別の公理は使わず、対と和の合成として得られる。定義の向きに注意してほしい。`∪` は対に `⋃` を適用して作られるのであり、その逆ではない。
<!--/-->

```agda
  pair-spec a b = ℩-spec (hasPair a b)

  ⋃ : S → S
  ⋃ a = ℩ (hasUnion a)

  _∪_ : S → S → S
  a ∪ b = ⋃ (pair a b)
```

<!--en-->
Separation becomes an operation in the formula itself: `separate a φ` applies `℩` to the separation certificate at `a` and the formula `φ`, so the resulting set depends on a piece of object-language syntax. Its specification again quotes `℩-spec` verbatim, giving `x ∈ˢ separate a φ ≡ (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)` for every `x`: membership combines belonging to `a` with satisfying `φ`.
<!--zh-->
分离成为以公式为参数的运算：`separate a φ` 把 `℩` 用于 `a` 与公式 `φ` 处的分离证书，因此所得集合依赖一段对象语言语法。其规格同样逐字引用 `℩-spec`，给出对每个 `x` 的 `x ∈ˢ separate a φ ≡ (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)`：成员关系由「属于 `a`」与「满足 `φ`」合成。
<!--ja-->
分出は、論理式そのものを引数とする演算になる。`separate a φ` は `a` と論理式 `φ` における分出の証拠に `℩` を適用するので、得られる集合は対象言語の構文の一部に依存する。その仕様もやはり `℩-spec` をそのまま引用し、すべての `x` について `x ∈ˢ separate a φ ≡ (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)` を与える。所属とは、`a` への属することと `φ` の充足の連言である。
<!--/-->

```agda
  separate : (a : S) → Formula S 1 → S
  separate a φ = ℩ (hasSeparation a φ)

  separate-spec : ∀ a φ → IsSetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)) (separate a φ)
  separate-spec a φ = ℩-spec (hasSeparation a φ)
```

<!--en-->
The power set operation `𝒫 a` extracts the power set certificate of `a`. Read off through the class it realizes, its members are exactly the subsets of `a`, in the sense of the relation `⊆ˢ` between sets.
<!--zh-->
幂集运算 `𝒫 a` 提取 `a` 的幂集证书。经由它实现的类读出，其元素恰是 `a` 的子集，这里的子集按集合之间的关系 `⊆ˢ` 理解。
<!--ja-->
冪集合の演算 `𝒫 a` は `a` の冪集合の証拠を取り出す。それが実現するクラスを通して読めば、その要素はちょうど `a` の部分集合であり、部分集合は集合の間の関係 `⊆ˢ` の意味で理解する。
<!--/-->

```agda
  𝒫 : S → S
  𝒫 a = ℩ (hasPower a)
```

<!--en-->
The axiom of infinity yields its set in the same way. As with every other unique existence, `ω` is the centre extracted by `℩` from `hasInfinity`. Because the class realized is exactly the class of elements equal to some numeral, the specification `℩-spec` says every member of `ω` is equal to some numeral; that is what makes this formulation usable as the set of naturals, not merely a set into which the numerals embed.
<!--zh-->
无穷公理以同样的方式给出它的集合。与其他唯一存在一样，`ω` 是 `℩` 从 `hasInfinity` 取出的中心。由于被实现的类恰是与某个数码相等的元素组成的类，规格 `℩-spec` 说 `ω` 的每个元素都与某个数码相等；正是这一点使这种表述可以直接当作自然数集来用，而不只是数码能嵌入其中的一个集合。
<!--ja-->
無限公理も同じやり方で集合を与える。他の一意存在と同様に、`ω` は `℩` が `hasInfinity` から取り出す中心である。実現されるクラスがちょうどある数項に等しい要素のクラスであるため、仕様 `℩-spec` は `ω` のすべての要素がある数項と等しいことを述べる。この定式化を自然数の集合として直接使えるのはこのためであり、数項が埋め込まれる単なる集合ではない。
<!--/-->

```agda
  ω : S
  ω = ℩ hasInfinity
```

<!--en-->
## Intersection derived from separation

Binary intersection is deliberately **not** a field. The two-symbol formula `var zero ∈̇ con b`{.Agda} says "the variable is a member of `b`"; pass it to `separate`{.Agda} at `a` and the axioms return `a ∩ b`. Its specification is exactly the separation specification, verbatim, because satisfaction of that formula computes to `x ∈ˢ b` by the defining clauses of `⊨`. This is a worked example of the general pattern: whenever a host predicate can be named by a formula, separation turns it into a set.
<!--zh-->
## 由分离导出的交

二元交刻意**不设**为字段。两个符号的公式 `var zero ∈̇ con b`{.Agda} 表示「该变元是 `b` 的元素」；把它传给 `separate`{.Agda} 并作用于 `a`，分离公理就给出 `a ∩ b`。它的规格与分离的规格完全相同，因为按 `⊨` 的定义子句，该公式的满足直接计算为 `x ∈ˢ b`。这是一般模式的一次具体运用：凡能被公式指名的宿主谓词，分离都能把它变成集合。
<!--ja-->
## 分出から導かれる共通部分

二項の共通部分は意図的にフィールドに**しない**。二つの記号からなる論理式 `var zero ∈̇ con b`{.Agda} は「その変数が `b` の要素である」と述べる。これを `a` における `separate`{.Agda} に渡せば、公理が `a ∩ b` を返す。その仕様は分出の仕様そのままであり、`⊨` の定義節によってこの論理式の充足が `x ∈ˢ b` として計算されるからである。これは一般のパターンの実例である。論理式で名指せるホストの述語は、分出によって集合にできる。
<!--/-->

<!--en-->
The definition is one line of applied syntax: `a ∩ b` separates `a` along the formula whose only content is the atomic membership statement `var zero ∈̇ con b`. Because the constant `b` denotes itself under the interpretation `id`{.Agda}, satisfying that formula at the environment `x ∷ []` reduces, by the defining clauses of satisfaction, to the truth value `x ∈ˢ b`. The specification theorem is then the separation specification at this particular formula, unchanged: membership in the intersection is the conjunction `x ∈ˢ a ∧ x ∈ˢ b`. No new axiom and no new existence proof are spent; a two-symbol formula already names a host predicate that separation can realize.
<!--zh-->
定义是应用语法的一行：`a ∩ b` 沿着那条内容仅为原子元素断言 `var zero ∈̇ con b` 的公式分离 `a`。由于常元 `b` 在解释 `id`{.Agda} 下指自身，在环境 `x ∷ []` 下满足该公式，按满足关系的定义子句化归为真值 `x ∈ˢ b`。于是规格定理就是分离规格在该特定公式上的原样引用：交中的成员关系是合取 `x ∈ˢ a ∧ x ∈ˢ b`。不需要新公理，也不需要新的存在性证明；一条双符号公式已经指名了分离能够实现的一个宿主谓词。
<!--ja-->
定義は構文を適用した一行である。`a ∩ b` は、内容が原子式の所属主張 `var zero ∈̇ con b` だけである論理式に沿って `a` を分出する。定数 `b` は解釈 `id`{.Agda} の下で自分自身を指すので、環境 `x ∷ []` でこの論理式を充足することは、充足関係の定義節によって真理値 `x ∈ˢ b` へと計算される。したがって仕様定理は、この特定の論理式での分出の仕様をそのまま引用したものであり、共通部分への所属は連言 `x ∈ˢ a ∧ x ∈ˢ b` である。新しい公理も存在の新しい証明も要らない。二つの記号からなる論理式が、分出が実現できるホストの述語をすでに名指しているのである。
<!--/-->

```agda
  _∩_ : S → S → S
  a ∩ b = separate a (var zero ∈̇ con b)

  ∩-spec : ∀ a b x → (x ∈ˢ (a ∩ b)) ≡ ((x ∈ˢ a) T.∧ (x ∈ˢ b))
  ∩-spec a b x = separate-spec a (var zero ∈̇ con b) x
```

<!--en-->
## First theorems

Extensionality upgrades the whole existence machinery once and for all: by `setOf-unique`, whenever a class has a realizer, that realizer is the unique realizer, and the realizer's type is contractible with it as center. Every derived set of this chapter therefore comes with its uniqueness.

## ZFC: choice as an extension

The **axiom of choice** is taken in choice-set form: given a set `a` whose members are nonempty and pairwise disjoint, some set meets each member of `a` in exactly one point. This form is stated with membership and the derived intersection alone; its equivalence with the other formulations is model-internal mathematics, deferred until needed. The existential `T.∃[ f ]`{.Agda} of the truth values appears around nonemptiness, the evidence of a shared point, and the existence of a choice set. Thus the axiom asserts existence without selecting witnesses globally. Keeping it as a separate extension rather than a field of the base record preserves the distinction between what ZF proves and what choice adds.
<!--zh-->
## 最初的定理

外延公理把整套存在机制一次性升级：由 `setOf-unique`，凡是有实现者的类，该实现者就是唯一实现者，且实现者类型以它为中心可缩。因此本章的每个派生集合都带有唯一性。

## ZFC：作为扩展的选择公理

这里采用选择集形式的**选择公理**：给定集合 `a`，若其元素非空且两两不交，则存在一个集合，与 `a` 的每个元素恰交于一点。该形式只用成员关系和派生的交即可陈述；它与其他形式的等价性属于模型内部的数学，留待需要时证明。真值的存在量化 `T.∃[ f ]`{.Agda} 分别包住非空性、公共点证据与选择集的存在。因此公理断言存在，却不在全局选定见证。把它保持为独立的扩展而非基础 record 的字段，正好保留了 ZF 所证与选择公理所增之间的区别。
<!--ja-->
## 最初の定理

外延性は存在の機構全体を一度に引き上げる。`setOf-unique` により、実現者をもつクラスではその実現者が一意の実現者であり、実現者の型はそれを中心として可縮である。したがって本章の派生集合は、どれも一意性を伴う。

## ZFC：選択公理による拡張

**選択公理**は選択集合の形で採る。集合 `a` の要素が空でなく互いに素であるとき、`a` の各要素とちょうど一点で交わる集合が存在する、というものである。この形は所属と派生した共通部分だけで述べられる。他の定式化との同値性はモデル内部の数学であり、必要になるまで先送りする。真理値の存在量化 `T.∃[ f ]`{.Agda} は、空でないこと、共有点の証拠、選択集合の存在をそれぞれ包む。したがって公理は存在を主張するが、証人を大域的に選ばない。これを基礎の record のフィールドにせず独立した拡張として保つことで、ZF が証明することと選択公理が追加することの区別が保たれる。
<!--/-->

<!--en-->
The ZFC record extends rather than repeats: its first field is an entire ZF model, and the line `open ... public` re-exports all its fields, so anything provable for a ZF model applies verbatim to a ZFC model. Only after this opening does the record declare its own new field, keeping the added axiom cleanly separated from the base theory.
<!--zh-->
ZFC record 采取扩展而非重复：它的第一个字段是一整个 ZF 模型，随后 `open ... public` 一行把其全部字段再导出，于是对 ZF 模型证明的一切都逐字适用于 ZFC 模型。record 只在这之后才声明自己的新字段，使新增公理与基础理论干净地分开。
<!--ja-->
ZFC の record は繰り返すのではなく拡張する。最初のフィールドは ZF モデル全体であり、続く `open ... public` の行がそのすべてのフィールドを再エクスポートする。したがって ZF モデルに対して証明されたことは、一字違わず ZFC モデルにも当てはまる。record が自らの新しいフィールドを宣言するのはこの開きの後だけであり、追加された公理は基礎理論からきれいに分離される。
<!--/-->

```agda
record isZFCModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    zf : isZFModel
  open isZFModel zf public
  field
```

<!--en-->
The two hypotheses of `hasChoice` say that `a` is a family of nonempty, pairwise disjoint sets, each in the reading of the truth values. Nonemptiness uses their existential: for each member `x` of `a` the truth value `T.∃[ (λ y → y ∈ˢ x) ]` holds, and no witness is chosen. Pairwise disjointness uses it too: if `x` and `y` are two members of `a` such that the truth value `T.∃[ (λ z → (z ∈ˢ x) T.∧ (z ∈ˢ y)) ]` of a shared point holds, then `x ≡ y`. Note the shape of the disjointness premise: its conclusion is a path in the host, fed by the truth value of a shared point.
<!--zh-->
`hasChoice` 的两条前提说 `a` 是由非空、两两不交的集合组成的族，各自按真值的读法理解。非空性用真值的存在量化：对 `a` 的每个元素 `x`，真值 `T.∃[ (λ y → y ∈ˢ x) ]` 成立，没有被选定的见证。两两不交同样如此：若 `a` 的两个元素 `x` 与 `y` 有公共点，即真值 `T.∃[ (λ z → (z ∈ˢ x) T.∧ (z ∈ˢ y)) ]` 成立，则 `x ≡ y`。注意不交前提的形状：其结论是宿主中的路径，由公共点的真值供料。
<!--ja-->
`hasChoice` の二つの仮定は、`a` が空でなく互いに素な集合の族であることを、真理値の読み方で述べる。空でないことは真理値の存在量化で述べられる。`a` の各要素 `x` について真理値 `T.∃[ (λ y → y ∈ˢ x) ]` が成り立ち、選ばれた証人はない。互いに素なことも同様である。`a` の二つの要素 `x` と `y` が共有点をもつ、つまり真理値 `T.∃[ (λ z → (z ∈ˢ x) T.∧ (z ∈ˢ y)) ]` が成り立つなら、`x ≡ y` である。素であるという前提の形に注意してほしい。その結論はホストのパスであり、共有点の真理値がそれに材料を供している。
<!--/-->

```agda
    hasChoice :
      (a : S)
      → ((x : S) → T.⟨ x ∈ˢ a ⟩ → T.⟨ T.∃[ (λ y → y ∈ˢ x) ] ⟩)
      → ((x y : S) → T.⟨ x ∈ˢ a ⟩ → T.⟨ y ∈ˢ a ⟩
           → T.⟨ T.∃[ (λ z → (z ∈ˢ x) T.∧ (z ∈ˢ y)) ] ⟩ → x ≡ y)
```

<!--en-->
The conclusion likewise uses the existential of the truth values: there exists a choice set `c` such that for every member `x` of `a`, the intersection `c ∩ x` has exactly one element, `∃!ˢ (λ z → z ∈ˢ (c ∩ x))`. The whole conclusion is one truth value, so the axiom supplies no distinguished choice set.
<!--zh-->
结论同样用真值的存在量化：存在一个选择集 `c`，使得对 `a` 的每个元素 `x`，交 `c ∩ x` 恰有一个元素，即 `∃!ˢ (λ z → z ∈ˢ (c ∩ x))`。整个结论是一个真值，因此公理不指定某个选择集。
<!--ja-->
結論も真理値の存在量化で述べられる。選択集合 `c` が存在し、`a` の各要素 `x` に対して共通部分 `c ∩ x` がちょうど一つの要素をもつ、つまり `∃!ˢ (λ z → z ∈ˢ (c ∩ x))` である。結論全体が一つの真理値なので、公理は特定の選択集合を指定しない。
<!--/-->

```agda
      → T.⟨ T.∃[ (λ c → T.∀[ (λ x → (x ∈ˢ a) T.⇒ ∃!ˢ (λ z → z ∈ˢ (c ∩ x))) ]) ] ⟩
```

<!--en-->
## The assumption-free core and its lift

Not every axiom costs the same. A structure built without any assumption may already satisfy extensionality, foundation, the empty set, pairing and infinity, together with separation for the formulas whose quantifiers are bounded, while union, power set, separation for arbitrary formulas and replacement need more. Replacement belongs to the second group because its hypothesis is a truth value: turning a unique existence in the truth values into values given as data is a principle about the carrier, not a construction. To record which axiom consumes what, the axioms are split into two records. Because every axiom is a named type, the split restates nothing: each record lists the named axioms that it holds. Separation appears in the first record in a restricted form: by a formula of the class `Δ₀`{.Agda}, whose quantifiers are bounded.

**Definition** (`isZF₀Model`{.Agda}) A weak model of ZF provides extensionality, foundation, the empty set, pairing, separation by `Δ₀`{.Agda} formulas, and infinity. Each field that it shares with `isZFModel`{.Agda} has the same name and the same named axiom as its type.
<!--zh-->
## 无假设的核心及其提升

并非每条公理的代价都相同。一个不借助任何假设构造的结构，可能已经满足外延、基础、空集、配对与无穷，以及对量词有界的公式的分离；而并、幂集、对任意公式的分离与替换则需要更多。替换属于后一组，因为它的前提是一个真值：把真值中的唯一存在变成作为数据给出的值，是关于载体的一条原理，而不是一个构造。为了记录每条公理消耗了什么，公理被分成两个 record。由于每条公理都是具名类型，拆分时无需重述任何陈述：每个 record 只列出它所持有的具名公理。分离在第一个 record 中以受限形式出现：按 `Δ₀`{.Agda} 类公式分离，这类公式的量词都是有界的。

**定义** (`isZF₀Model`{.Agda}) ZF 的弱模型提供外延、基础、空集、配对、按 `Δ₀`{.Agda} 公式的分离，以及无穷。凡是与 `isZFModel`{.Agda} 共有的字段，都有相同的名字，并以相同的具名公理为类型。
<!--ja-->
## 仮定のない核とその持ち上げ

すべての公理が同じ代価をもつわけではない。仮定なしに構成した構造が、外延性、基礎、空集合、対、無限、さらに量化子が有界な論理式による分出をすでに満たし、和集合、冪集合、任意の論理式による分出、置換だけがそれ以上を必要とすることがある。置換が後者に入るのは、その仮定が真理値だからである。真理値の中の一意存在を、データとして与えられた値に変えることは、台についての原理であって構成ではない。どの公理が何を消費するかを記録するため、公理を二つの record に分ける。どの公理も名前つきの型なので、分けても言明を書き直す必要はない。各 record は自分がもつ名前つきの公理を並べるだけである。分出は一つ目の record に制限された形で現れる。量化子が有界である `Δ₀`{.Agda} の論理式による分出である。

**定義** (`isZF₀Model`{.Agda}) ZF の弱いモデルは、外延性、基礎、空集合、対、`Δ₀`{.Agda} の論理式による分出、無限を与える。`isZFModel`{.Agda} と共通のフィールドは、同じ名前をもち、同じ名前つきの公理を型とする。
<!--/-->

```agda
record isZF₀Model : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional     : Extensionality
    foundation      : Foundation
    hasEmpty        : EmptySet
```

<!--en-->
Pairing keeps its unique-existence form, and separation is the restricted axiom `SeparationΔ₀`{.Agda}.
<!--zh-->
配对保持唯一存在的形式，分离则是受限的公理 `SeparationΔ₀`{.Agda}。
<!--ja-->
対は一意存在の形のままであり、分出は制限された公理 `SeparationΔ₀`{.Agda} である。
<!--/-->

```agda
    hasPair         : Pairing
    hasSeparationΔ₀ : SeparationΔ₀
```

<!--en-->
The remaining fields describe infinity as in `isZFModel`{.Agda}: the chain `numeral`{.Agda} is a field, and the two equations and the axiom of infinity take it as their argument.
<!--zh-->
其余字段与 `isZFModel`{.Agda} 中一样描述无穷：数码链 `numeral`{.Agda} 是一个字段，两条方程与无穷公理都以它为参数。
<!--ja-->
残りのフィールドは `isZFModel`{.Agda} と同じように無限を記述する。数項の列 `numeral`{.Agda} は一つのフィールドであり、二つの等式と無限公理はそれを引数にとる。
<!--/-->

```agda
    numeral         : ℕ → S
    numeral-zero    : NumeralZero numeral
    numeral-suc     : NumeralSuc numeral
    hasInfinity     : Infinity numeral
```

<!--en-->
**Definition** (`ZFLift`{.Agda}) A lift of a weak model supplies the four remaining axioms: union, separation for every formula, replacement, and power set. These axioms do not refer to the weak model, so the record takes no parameter; the weak model and its lift meet only in `assemble`{.Agda} below.
<!--zh-->
**定义** (`ZFLift`{.Agda}) 弱模型的提升提供其余四条公理：并、对任意公式的分离、替换，以及幂集。这些公理不涉及弱模型，所以这个 record 不带参数；弱模型与它的提升只在下面的 `assemble`{.Agda} 中相遇。
<!--ja-->
**定義** (`ZFLift`{.Agda}) 弱いモデルの持ち上げは、残る四つの公理、すなわち和集合、任意の論理式による分出、置換、冪集合を与える。これらの公理は弱いモデルに言及しないので、この record はパラメータをとらない。弱いモデルとその持ち上げは、以下の `assemble`{.Agda} で初めて出会う。
<!--/-->

```agda
record ZFLift : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasUnion       : Union
    hasSeparation  : Separation
```

<!--en-->
Replacement is the full axiom `Replacement`{.Agda}, with its hypothesis in the truth values, and power set closes the list.
<!--zh-->
替换是完整的公理 `Replacement`{.Agda}，其前提在真值中陈述；幂集结束这个列表。
<!--ja-->
置換は仮定を真理値で述べる完全な公理 `Replacement`{.Agda} であり、冪集合が一覧を締めくくる。
<!--/-->

```agda
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
**Construction** (`assemble`{.Agda}) A weak model and a lift of it form a model of ZF. The record is built from two modules: the fields of the weak model, without the restricted form of separation, and the fields of the lift. Each field of `isZFModel`{.Agda} is taken from the definition of the same name, and since all three records use the same named axioms, that definition already has the type the field asks for. The restricted form of separation is not needed, since the lift provides separation in full.
<!--zh-->
**构造** (`assemble`{.Agda}) 弱模型与它的提升合成 ZF 的模型。这个 record 由两个模块构造：去掉受限分离之后的弱模型字段，以及提升的字段。`isZFModel`{.Agda} 的每个字段都取自同名的定义；由于三个 record 用的是同样的具名公理，这个定义的类型已经就是该字段所要求的类型。受限形式的分离用不上，因为提升提供了完整的分离。
<!--ja-->
**構成** (`assemble`{.Agda}) 弱いモデルとその持ち上げから ZF のモデルが組み上がる。この record は二つのモジュールから作られる。制限された形の分出を除いた弱いモデルのフィールドと、持ち上げのフィールドである。`isZFModel`{.Agda} の各フィールドは同じ名前の定義から取られ、三つの record が同じ名前つきの公理を使うので、その定義の型はすでにフィールドが求める型になっている。持ち上げが分出を完全な形で与えるので、制限された形の分出は使わない。
<!--/-->

```agda
assemble : isZF₀Model → ZFLift → isZFModel
assemble zf₀ lf = record { isZF₀Model zf₀ hiding ( hasSeparationΔ₀ ) ; ZFLift lf }
```

<!--en-->
The record `isZFModel`{.Agda} does not mention the split. A model theorem proved as `assemble`{.Agda} of a weak model and a lift carries its own account of the assumptions it uses: whatever the weak model needs is needed by every field it supplies, and whatever the lift needs is spent only on union, full separation, replacement and power set.
<!--zh-->
record `isZFModel`{.Agda} 并不提及这次拆分。以 `assemble`{.Agda} 合成弱模型与提升而证明的模型定理，自带它所用假设的账目：弱模型所需要的，就是它提供的每个字段所需要的；提升所需要的，只花在并、完整的分离、替换与幂集上。
<!--ja-->
record `isZFModel`{.Agda} はこの分割に言及しない。弱いモデルと持ち上げの `assemble`{.Agda} として証明したモデルの定理は、自分が使う仮定の帳簿を携えている。弱いモデルが必要とするものは、それが与える各フィールドが必要とするものであり、持ち上げが必要とするものは、和集合、完全な分出、置換、冪集合だけに使われる。
<!--/-->

<!--en-->
## The basic axioms and their lift

A model built inside the hierarchy, such as the constructible universe, has a different account. Its construction may itself consume part of the assumption, so no field is free; and its separation is limited to the formulas of the object language, so separation by an arbitrary small condition is not available. What can still be recorded is which axioms need nothing beyond the construction. The basic axioms are extensionality, foundation, the empty set, pairing, union, separation by `Δ₀`{.Agda} formulas and infinity; separation for every formula, replacement and power set form the lift.

**Definition** (`isBasicModel`{.Agda}) A basic model provides the basic axioms. Its fields have the names and the named axioms of the corresponding fields of `isZFModel`{.Agda}, except that separation is the restricted axiom `SeparationΔ₀`{.Agda}.
<!--zh-->
## 基本公理及其提升

在[层级]{.term-ref #hierarchy}内部构造的模型，例如可构造宇宙，有另一种账目。它的构造本身可能就消耗了假设的一部分，所以没有哪个字段是免费的；它的分离又只限于对象语言的公式，所以无法按任意的小条件分离。仍然可以记录的是：哪些公理在构造之外不再需要任何东西。基本公理是外延、基础、空集、配对、并、按 `Δ₀`{.Agda} 公式的分离与无穷；对任意公式的分离、替换与幂集构成提升。

**定义** (`isBasicModel`{.Agda}) 基本模型提供各条基本公理。它的字段沿用 `isZFModel`{.Agda} 中对应字段的名字与具名公理，只是分离换成受限的公理 `SeparationΔ₀`{.Agda}。
<!--ja-->
## 基本公理とその持ち上げ

構成可能宇宙のように[階層]{.term-ref #hierarchy}の内部で構成したモデルは、別の帳簿をもつ。その構成自体が仮定の一部を消費することがあるので、無償のフィールドはない。また分出は対象言語の論理式に限られるので、任意の小さな条件による分出は使えない。それでも記録できるのは、どの公理が構成以上のものを何も必要としないかである。基本公理は、外延性、基礎、空集合、対、和集合、`Δ₀`{.Agda} の論理式による分出、無限である。任意の論理式による分出、置換、冪集合が持ち上げをなす。

**定義** (`isBasicModel`{.Agda}) 基本モデルは基本公理を与える。そのフィールドは `isZFModel`{.Agda} の対応するフィールドの名前と名前つきの公理をそのまま使う。ただし分出は制限された公理 `SeparationΔ₀`{.Agda} である。
<!--/-->

```agda
record isBasicModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    extensional     : Extensionality
    foundation      : Foundation
    hasEmpty        : EmptySet
```

<!--en-->
Pairing and union build sets from given ones, and `Δ₀`{.Agda}-separation cuts a set by a formula whose quantifiers are bounded.
<!--zh-->
配对与并由给定的集合构造集合，`Δ₀`{.Agda} 分离则按量词有界的公式切分一个集合。
<!--ja-->
対と和集合は与えられた集合から集合を作り、`Δ₀`{.Agda} 分出は量化子が有界な論理式で集合を切り出す。
<!--/-->

```agda
    hasPair         : Pairing
    hasUnion        : Union
    hasSeparationΔ₀ : SeparationΔ₀
```

<!--en-->
The numerals and infinity are the same four fields as in `isZFModel`{.Agda}.
<!--zh-->
数码与无穷就是 `isZFModel`{.Agda} 中的那四个字段。
<!--ja-->
数項と無限は `isZFModel`{.Agda} と同じ四つのフィールドである。
<!--/-->

```agda
    numeral         : ℕ → S
    numeral-zero    : NumeralZero numeral
    numeral-suc     : NumeralSuc numeral
    hasInfinity     : Infinity numeral
```

<!--en-->
**Definition** (`BasicLift`{.Agda}) A lift of a basic model supplies separation for every formula, replacement and power set. Like `ZFLift`{.Agda}, it takes no parameter.
<!--zh-->
**定义** (`BasicLift`{.Agda}) 基本模型的提升提供对任意公式的分离、替换与幂集。与 `ZFLift`{.Agda} 一样，它不带参数。
<!--ja-->
**定義** (`BasicLift`{.Agda}) 基本モデルの持ち上げは、任意の論理式による分出、置換、冪集合を与える。`ZFLift`{.Agda} と同じく、パラメータをとらない。
<!--/-->

```agda
record BasicLift : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    hasSeparation  : Separation
    hasReplacement : Replacement
    hasPower       : PowerSet
```

<!--en-->
**Construction** (`assembleBasic`{.Agda}) A basic model and its lift give a model of ZF, in the same way: the fields of the basic model without `Δ₀`{.Agda}-separation, together with the fields of the lift.
<!--zh-->
**构造** (`assembleBasic`{.Agda}) 基本模型与它的提升以同样的方式给出 ZF 的模型：去掉 `Δ₀`{.Agda} 分离之后的基本模型字段，加上提升的字段。
<!--ja-->
**構成** (`assembleBasic`{.Agda}) 基本モデルとその持ち上げは、同じやり方で ZF のモデルを与える。`Δ₀`{.Agda} 分出を除いた基本モデルのフィールドと、持ち上げのフィールドである。
<!--/-->

```agda
assembleBasic : isBasicModel → BasicLift → isZFModel
assembleBasic zb lf = record { isBasicModel zb hiding ( hasSeparationΔ₀ ) ; BasicLift lf }
```

<!--en-->
## Recap

Each axiom of ZF is stated once, as a named type, for a structure and a family `𝒯`{.Agda} of truth-value objects, and every record of this chapter lists these names. The axioms use only the operations of the truth-value objects, so they mean the same thing in the strong form and in the stable reading. A model of ZF is a record with three kinds of fields: extensionality, which makes realizers unique; unique-existence fields for empty set, pair, union, separation, replacement and power set, with separation and replacement restricted to the book's own formulas, and with the functionality hypothesis of replacement stated as one truth value of unique existence (`∃!ˢ`{.Agda}) while its image is data; and foundation, stated at the meta level as the sheafified well-foundedness `WellFounded♯` of membership, so that induction into null propositions and recursion into sheaves along membership are available and no infinite descending chain exists. `℩` turns fields into operations whose specifications are projections; binary union and successor are composites, and intersection was obtained from separation plus a two-symbol formula whose satisfaction computes directly. Infinity enters as the numeral chain, a field `ℕ → S` fixed by raw membership equations, and this formulation makes `ω` a set all of whose members are numerals. Where unique witnesses can be extracted, `replacement-from-data`{.Agda} turns a proof of replacement with the images as data into the axiom. `isZFCModel`{.Agda} adds choice on top, with nonemptiness, shared-point evidence and the conclusion stated with the existential of the truth values, and with `∃!ˢ`{.Agda} for each chosen intersection. Finally, the ledger records reuse the same named axioms: `isZF₀Model`{.Agda} collects the fields that a structure may satisfy without assumptions and `ZFLift`{.Agda} the four that remain, `isBasicModel`{.Agda} and `BasicLift`{.Agda} split the axioms for a model built inside the hierarchy, and `assemble`{.Agda} and `assembleBasic`{.Agda} join each pair into `isZFModel`{.Agda}.
<!--zh-->
## 小结

ZF 的每条公理都针对一个结构与一族真值对象 `𝒯`{.Agda} 只陈述一次，写成一个具名类型，本章的每个 record 都列出这些名字。公理只用到真值对象的运算，所以在强形式与稳定读法中含义相同。ZF 模型是一个含三类字段的 record：外延性，它使实现者唯一；空集、配对、并、分离、替换、幂集的唯一存在字段，其中分离与替换限于本书自己的公式，替换的函数性前提陈述为一个唯一存在的真值 (`∃!ˢ`{.Agda})，而像集是数据；以及基础公理，作为成员关系的层化良基性 `WellFounded♯` 陈述在元层面，从而沿成员关系向零化命题的归纳与向[层]{.term-ref #sheaf}的递归可用，且不存在无穷下降链。`℩` 把字段转为运算，其规格都是投影；二元并与后继是复合，交则由分离加一条满足关系直接计算的双符号公式得到。无穷以数码链进入，即由裸元素方程确定的字段 `ℕ → S`；这种表述使 `ω` 成为元素全为数码的集合。在能提取唯一见证的地方，`replacement-from-data`{.Agda} 把以像为数据的替换证明变为公理。`isZFCModel`{.Agda} 在此之上添加选择公理，其中非空性、公共点证据与结论都用真值的存在量化陈述，每个所选交集则用 `∃!ˢ`{.Agda}。最后，账目 record 沿用同样的具名公理：`isZF₀Model`{.Agda} 收集结构可以不借假设而满足的字段，`ZFLift`{.Agda} 收集其余四个；`isBasicModel`{.Agda} 与 `BasicLift`{.Agda} 为在[层级]{.term-ref #hierarchy}内部构造的模型拆分公理；`assemble`{.Agda} 与 `assembleBasic`{.Agda} 把每一对合成 `isZFModel`{.Agda}。
<!--ja-->
## まとめ

ZF の各公理は、構造と真理値対象の族 `𝒯`{.Agda} について名前つきの型として一度だけ述べられ、本章の record はどれもこれらの名前を並べる。公理は真理値対象の演算しか使わないので、強い形でも安定な読み方でも同じことを意味する。ZF モデルは三種のフィールドをもつ record である。実現者を一意にする外延性。空集合、対、和集合、分出、置換、冪集合の一意存在のフィールドで、分出と置換は本書自身の論理式に限り、置換の関数性の仮定は一意存在の一つの真理値 (`∃!ˢ`{.Agda}) として述べ、像はデータである。そして基礎の公理は、所属の層化された整礎性 `WellFounded♯` としてメタレベルで述べられ、所属に沿った零化命題への帰納と層への再帰が使え、無限降下列は存在しない。`℩` はフィールドを演算に変え、その仕様は射影である。二項の和集合と後者は合成であり、共通部分は分出と、充足が直接計算される二つの記号の論理式から得られた。無限は数項の列、すなわち生の所属の等式で固定されるフィールド `ℕ → S` として入り、この定式化は `ω` を要素がすべて数項である集合にする。一意な証人を取り出せるところでは、`replacement-from-data`{.Agda} が像をデータとする置換の証明を公理に変える。`isZFCModel`{.Agda} はその上に選択公理を加える。空でないこと、共有点の証拠、結論は真理値の存在量化で述べられ、選んだ各共通部分には `∃!ˢ`{.Agda} を使う。最後に、帳簿の record は同じ名前つきの公理を使う。`isZF₀Model`{.Agda} は構造が仮定なしに満たしうるフィールドを集め、`ZFLift`{.Agda} は残る四つを集める。`isBasicModel`{.Agda} と `BasicLift`{.Agda} は[階層]{.term-ref #hierarchy}の内部で構成したモデルのために公理を分け、`assemble`{.Agda} と `assembleBasic`{.Agda} がそれぞれの組を `isZFModel`{.Agda} に組み上げる。
<!--/-->
