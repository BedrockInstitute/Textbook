```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the satisfaction table
<!--zh-->
# 满足关系表的 Δ₀ 描述
<!--ja-->
# 充足関係表の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter describes the satisfaction table of a constructible stage by a bounded formula, so that formulas interpreted in the constructible universe can recognize a candidate set as that table. The formula packages the tower of environments, the domain of formula codes and the recursive clauses of the table, and the chapter proves it correct in both directions (`sat-complete`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章用有界公式描述可构造[层]{.term-ref #stage}的满足关系表，使在可构造宇宙中解释的公式能够把一个候选集合识别为这张表。该公式封装了环境塔、公式码域与表的递归子句；本章证明它在两个方向上都正确 (`sat-complete`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能段階の充足関係表を有界論理式で記述し、構成可能宇宙で解釈される論理式が、候補の集合をこの表として認識できるようにする。この論理式は環境の塔、論理式の符号領域、表の再帰的な節をまとめたものであり、本章はそれが両方向で正しいことを証明する (`sat-complete`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.SatisfactionDescription {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∧ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; _⊨_ )
open import L.Coding.EnvironmentSet {ℓ} (NullResizing→Description nr) Ω♯r using ( envSet )
open import L.Coding.CodeSet {ℓ} (NullResizing→Description nr) Ω♯r using ( AllCodes; AllCodes-out; key∈AllCodes; keyS )
open import L.Coding.UniformSatisfaction {ℓ} (NullResizing→Description nr) Ω♯r using ( module Table; val-at )
open import L.Coding.PinnedRecursion {ℓ} (NullResizing→Description nr) Ω♯r using ( module Match ) public
open import L.Coding.PinnedRecursion {ℓ} (NullResizing→Description nr) Ω♯r using ( module SatSoundC; module SatHoldsC )
open import L.Coding.Quantification {ℓ} Ω♯r using ( f0; down )
open import L.Coding.CodeAlphabet {ℓ} Ω♯r using ( module Alphabet )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags; codesAt; Δ₀-codesAt )
open import L.Coding.CodeDomainAdequacy {ℓ} (NullResizing→Description nr) Ω♯r
  using ( module CodesSound; module CodesComplete; module CodesHolds )
open import L.Coding.EnvironmentTower {ℓ} (NullResizing→Description nr) Ω♯r using ( towerAt; Δ₀-towerAt; module Tower; module TowerRead; module TowerHolds )
open import L.Coding.SatisfactionClauses {ℓ} Ω♯r using ( tableAt; tableAt-out; Δ₀-tableAt )
open import L.Coding.SatisfactionClauseSemantics {ℓ} (NullResizing→Description nr) Ω♯r using ( module Frame; module Bridge )
open import L.Coding.SatisfactionGraphSet {ℓ} (NullResizing→Description nr) Ω♯r using ( module SatGraph )
```

<!--en-->
## The setting

The recursion that defines satisfaction runs over formulas, and a formula of the object language cannot call it. The preceding chapters therefore described the pieces of its graph by bounded formulas, each speaking about the sets at some variable positions of an environment: `towerAt`{.Agda} for the tower of environment sets, `codesAt`{.Agda} for the set of keys of formulas, and `tableAt`{.Agda} for the table that pairs each key with its value. A description is useful only if it is faithful: whatever satisfies it records the intended objects, and the intended objects satisfy it. This chapter conjoins the three descriptions into one formula `satAt`{.Agda} and proves both halves of faithfulness for the conjunction.

The data are held at named positions of one environment `γ`{.Agda} of constructible sets: the candidate table at `T`{.Agda}, a carrier `W`{.Agda} at `w`{.Agda}, the candidate set of keys at `C`{.Agda}, the candidate tower at `E`{.Agda}, and the numerals of the ten constructor tags at the ten positions `N`{.Agda}. Both directions assume that the position `w`{.Agda} holds `W`{.Agda} and that the tag positions hold their numerals (`Tags`{.Agda}), because a formula can name a numeral only through a position. Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}, and satisfaction in the constructible universe is `γ ⊨ φ`{.Agda}, the shared satisfaction relation imported from `L.Constructible`{.Agda}.
<!--zh-->
## 设定

定义满足关系的递归以公式为对象，而对象语言的公式不能调用它。因此前面几章用有界公式描述这个递归的图的各个部分，每条公式谈论环境中某些变元位置上的集合：`towerAt`{.Agda} 描述环境集合之塔，`codesAt`{.Agda} 描述公式的键之集，`tableAt`{.Agda} 描述把每个键与其取值配成对的表。描述只有忠实才有用：凡满足它的集合记录的都是预期的对象，而预期的对象也满足它。本章把这三条描述合取成一条公式 `satAt`{.Agda}，并对这个合取证明忠实性的两个方向。

数据保存在由可构造集合组成的同一个环境 `γ`{.Agda} 的命名位置上：候选表在 `T`{.Agda}，载体 `W`{.Agda} 在 `w`{.Agda}，候选的键集在 `C`{.Agda}，候选的塔在 `E`{.Agda}，十个构造子标签的数码在十个位置 `N`{.Agda}。两个方向都假设位置 `w`{.Agda} 保存 `W`{.Agda}，并且标签位置保存各自的数码 (`Tags`{.Agda})，因为公式只能通过位置来指名数码。可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}，可构造宇宙中的满足关系记作 `γ ⊨ φ`{.Agda}，即从 `L.Constructible`{.Agda} 导入的共用满足关系。
<!--ja-->
## 設定

充足関係を定義する再帰は論理式の上を走るが、対象言語の論理式はそれを呼び出せない。そこで前の諸章は、その再帰のグラフの各部分を有界な論理式で記述した。各論理式は、環境のいくつかの変数位置にある集合について語る。`towerAt`{.Agda} は環境集合の塔を、`codesAt`{.Agda} は論理式の鍵の集合を、`tableAt`{.Agda} は各鍵とその値を対にする表を記述する。記述が役に立つのは、それが忠実なときに限る。すなわち、それを満たすものは意図した対象を記録し、意図した対象はそれを満たす。本章はこの三つの記述を連言で一つの論理式 `satAt`{.Agda} にまとめ、この連言について忠実性の両方向を証明する。

データは、構成可能集合からなる一つの環境 `γ`{.Agda} の名前の付いた位置に保持される。候補の表は `T`{.Agda}、台 `W`{.Agda} は `w`{.Agda}、候補の鍵の集合は `C`{.Agda}、候補の塔は `E`{.Agda}、十個の構成子のタグの数項は十個の位置 `N`{.Agda} にある。論理式は数項を位置を通してしか指せないので、どちらの方向でも、位置 `w`{.Agda} が `W`{.Agda} を保持し、タグの位置がそれぞれの数項を保持すること (`Tags`{.Agda}) を仮定する。構成可能宇宙の要素は構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda}、構成可能宇宙での充足関係は `γ ⊨ φ`{.Agda} と書く。この充足関係は `L.Constructible`{.Agda} から取り込む共有のものである。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Soundness

Suppose a candidate satisfies the three descriptions. Soundness says that it then records the canonical objects, in the following senses. The members of `C`{.Agda} are exactly the keys of formulas over `W`{.Agda}. The pairs in the tower `E`{.Agda} are exactly the standard entries, each pairing a numeral `# k`{.Agda} with the set of environments of length `k`{.Agda} over `W`{.Agda}. An entry of the table `T`{.Agda} at the key of a formula records the satisfaction set of that formula, and every canonical code has an entry. The argument runs in layers. The tower is read first, which fixes the arities. The arities make the set of keys sound and complete. Totality and the ten clauses then pin the table to the recursion, and a last step collects the results as six reading rules, `C-out`{.Agda}, `C-in`{.Agda}, `E-out`{.Agda}, `E-in`{.Agda}, `T-out`{.Agda} and `T-in`{.Agda}.

The module `SatSound`{.Agda} carries this out. Its parameters are the positions, the carrier `W`{.Agda}, the equation `qw`{.Agda} and the tag hypothesis `tg`{.Agda}, together with `hE`{.Agda}, `hC`{.Agda} and `hT`{.Agda}, which say that `towerAt`{.Agda}, `codesAt`{.Agda} and `tableAt`{.Agda} are satisfied. The three descriptions are assumed separately, because none of them follows from the other two.
<!--zh-->
## 可靠性

设一个候选满足上述三条描述。可靠性说，它此时记录的是典范对象，具体而言：`C`{.Agda} 的成员恰是以 `W`{.Agda} 的元素为常元的公式的键；塔 `E`{.Agda} 中的有序对恰是标准条目，每个条目把数码 `# k`{.Agda} 与 `W`{.Agda} 上长度为 `k`{.Agda} 的环境之集配成对；表 `T`{.Agda} 在公式的键处的条目记录这条公式的满足关系集，而每个典范的码都有条目。论证分层展开。先读取塔，由此确定元数；元数使键集既可靠又完备；然后全定义性与十条子句把表固定在递归上；最后一步把结果整理成六条读取规则 `C-out`{.Agda}、`C-in`{.Agda}、`E-out`{.Agda}、`E-in`{.Agda}、`T-out`{.Agda} 与 `T-in`{.Agda}。

模块 `SatSound`{.Agda} 完成这一论证。它的参数是各个位置、载体 `W`{.Agda}、等式 `qw`{.Agda} 与标签假设 `tg`{.Agda}，以及 `hE`{.Agda}、`hC`{.Agda}、`hT`{.Agda}，后三者分别说 `towerAt`{.Agda}、`codesAt`{.Agda}、`tableAt`{.Agda} 被满足。三条描述是分别假设的，因为其中任何一条都不能由另外两条推出。
<!--ja-->
## 健全性

候補が上の三つの記述を満たすとする。健全性は、このとき候補が正準な対象を記録することを述べる。具体的には次のとおりである。`C`{.Agda} の要素は、`W`{.Agda} の要素を定数とする論理式の鍵にちょうど一致する。塔 `E`{.Agda} の中の対はちょうど標準項目であり、各項目は数項 `# k`{.Agda} と `W`{.Agda} 上の長さ `k`{.Agda} の環境の集合を対にする。表 `T`{.Agda} の、論理式の鍵での項目はその論理式の充足集合を記録し、正準な符号にはどれも項目がある。論証は段をなして進む。まず塔を読んでアリティを定める。アリティは鍵の集合を健全かつ完全にする。次に全域性と十個の節が表を再帰に固定し、最後に結果を六つの読み取り規則 `C-out`{.Agda}、`C-in`{.Agda}、`E-out`{.Agda}、`E-in`{.Agda}、`T-out`{.Agda}、`T-in`{.Agda} に整理する。

モジュール `SatSound`{.Agda} がこの論証を実行する。その引数は、各位置、台 `W`{.Agda}、等式 `qw`{.Agda}、タグの仮定 `tg`{.Agda}、そして `hE`{.Agda}、`hC`{.Agda}、`hT`{.Agda} である。後の三つは、`towerAt`{.Agda}、`codesAt`{.Agda}、`tableAt`{.Agda} が充足されることを述べる。三つの記述は別々に仮定される。どの一つも他の二つからは従わないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatSound {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (hE : ⟨ γ ⊨ towerAt E w (N f0) ⟩♯) (hC : ⟨ γ ⊨ codesAt C w E N ⟩♯)
  (hT : ⟨ γ ⊨ tableAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The alphabet of `W`{.Agda} gives names `Ab`{.Agda} to the members of `W`{.Agda}, and `cd`{.Agda} codes a formula over those names. The keys of the table are built from such codes.
<!--zh-->
`W`{.Agda} 的字母表给 `W`{.Agda} 的元素取名 `Ab`{.Agda}，`cd`{.Agda} 给这些名字上的公式编码。表的键就由这样的码构成。
<!--ja-->
`W`{.Agda} のアルファベットは `W`{.Agda} の要素に名前 `Ab`{.Agda} を付け、`cd`{.Agda} はその名前の上の論理式を符号化する。表の鍵はこのような符号から作られる。
<!--/-->

```agda
  open Alphabet W
```

<!--en-->
The bridge of the clause semantics supplies `SatW ψ`{.Agda}, the satisfaction set of a formula `ψ`{.Agda} over the names, as an element of `S`{.Agda}. It is the set that every entry of a sound table has to record. The underlying sets at the three candidate positions are named `Tv`{.Agda}, `Cv`{.Agda} and `Ev`{.Agda}, and kept private.
<!--zh-->
子句语义的桥接模块提供 `SatW ψ`{.Agda}，即名字上的公式 `ψ`{.Agda} 的满足关系集，作为 `S`{.Agda} 的元素。每个可靠的表的条目都必须记录这个集合。三个候选位置上的[底层]{.gloss}集合分别命名为 `Tv`{.Agda}、`Cv`{.Agda} 与 `Ev`{.Agda}，并保持私有。
<!--ja-->
節の意味論の橋渡しのモジュールは、名前の上の論理式 `ψ`{.Agda} の充足集合 `SatW ψ`{.Agda} を `S`{.Agda} の要素として与える。健全な表の各項目が記録しなければならないのは、この集合である。三つの候補の位置にある基礎となる集合には `Tv`{.Agda}、`Cv`{.Agda}、`Ev`{.Agda} と名前を付け、非公開にしておく。
<!--/-->

```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
```

<!--en-->
The tower is read first. The module `TowerRead`{.Agda} turns `hE`{.Agda} into two rules: a pair in `Ev`{.Agda} is merely a standard entry, and every standard entry is in `Ev`{.Agda}. Forgetting the environment set, the outward rule gives `arity`{.Agda}: if the pair of `n`{.Agda} and `F`{.Agda} is in the tower, then `n`{.Agda} is merely a numeral `# k`{.Agda}. This is all that the description of the keys needs from the tower. Its shape half, the first component of `hC`{.Agda}, gives `CS`{.Agda}, which makes every member of `Cv`{.Agda} merely the key of a formula (`CodesSound`{.Agda}). Its closure half, the second component, together with the inward tower rule gives `CC`{.Agda}, which puts the key of every formula in `Cv`{.Agda} (`CodesComplete`{.Agda}).
<!--zh-->
先读取塔。模块 `TowerRead`{.Agda} 把 `hE`{.Agda} 变成两条规则：`Ev`{.Agda} 中的有序对仅仅是一个标准条目，而每个标准条目都在 `Ev`{.Agda} 中。忘掉环境集合，向外的规则给出 `arity`{.Agda}：若 `n`{.Agda} 与 `F`{.Agda} 的有序对在塔中，则 `n`{.Agda} 仅仅是某个数码 `# k`{.Agda}。键的描述从塔那里需要的就只有这些。它的形状部分，即 `hC`{.Agda} 的第一分量，给出 `CS`{.Agda}，使 `Cv`{.Agda} 的每个成员都仅仅是某条公式的键 (`CodesSound`{.Agda})。它的封闭部分，即第二分量，连同向内的塔规则给出 `CC`{.Agda}，把每条公式的键放进 `Cv`{.Agda} (`CodesComplete`{.Agda})。
<!--ja-->
まず塔を読む。モジュール `TowerRead`{.Agda} は `hE`{.Agda} を二つの規則に変える。`Ev`{.Agda} の中の対は単に標準項目であり、すべての標準項目は `Ev`{.Agda} に属する。環境集合を忘れると、外向きの規則から `arity`{.Agda} が得られる。`n`{.Agda} と `F`{.Agda} の対が塔にあるなら、`n`{.Agda} は単にある数項 `# k`{.Agda} である。鍵の記述が塔から必要とするのは、これだけである。その形の部分、すなわち `hC`{.Agda} の第一成分は `CS`{.Agda} を与え、`Cv`{.Agda} のすべての要素を、単にある論理式の鍵にする (`CodesSound`{.Agda})。閉性の部分、すなわち第二成分は、内向きの塔の規則とあわせて `CC`{.Agda} を与え、すべての論理式の鍵を `Cv`{.Agda} に入れる (`CodesComplete`{.Agda})。
<!--/-->

```agda
    module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
    arity : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev → ∥ Σ[ k ∶ ℕ ] (n .fst ≡ # k) ∥♯[ ℓ ]
    arity n F τ∈ = map♯ (λ { (k , (qk , _)) → k , qk }) (TR.entry-out n F τ∈)
    module CS = CodesSound C w E N γ W qw tg arity (hC .fst)
    module CC = CodesComplete C w E N γ W qw tg TR.entry-in (hC .snd)
```

<!--en-->
Two more modules put the machinery of the preceding chapters at these positions. `Fr`{.Agda} is the frame of the table description, which turns its bounded quantifiers into statements about elements of `S`{.Agda}. `SC`{.Agda} is the pinning argument `SatSoundC`{.Agda}: it takes the tower description, the closure of the set of keys under subcodes (`CS.closed`{.Agda}) and the table description, and shows that the values of the table are satisfaction sets.
<!--zh-->
再用两个模块把前面各章的工具放到这些位置上。`Fr`{.Agda} 是表描述的框架，它把其中的有界量词变成关于 `S`{.Agda} 的元素的陈述。`SC`{.Agda} 是固定取值的论证 `SatSoundC`{.Agda}：它取塔的描述、键集对子码的封闭性 (`CS.closed`{.Agda}) 与表的描述，证明表的取值是满足关系集。
<!--ja-->
さらに二つのモジュールが、前の諸章の道具をこれらの位置に据える。`Fr`{.Agda} は表の記述のフレームであり、その有界量化子を `S`{.Agda} の要素についての主張に変える。`SC`{.Agda} は値を固定する論証 `SatSoundC`{.Agda} である。塔の記述、鍵の集合が部分符号について閉じていること (`CS.closed`{.Agda})、表の記述を受け取り、表の値が充足集合であることを示す。
<!--/-->

```agda
    module Fr = Frame T w C E N γ tg
    module SC = SatSoundC T w C E N γ W qw tg hE CS.closed hT
```

<!--en-->
The table description is a conjunction of totality, the on-domain condition and the ten clauses. Totality says that every key in the set of keys has an entry, and the on-domain condition says that every entry has its key in the set of keys. The reading `tableAt-out`{.Agda} takes the conjunction apart. The two conditions are named `hTot`{.Agda} and `hOn`{.Agda}, and the clauses stay inside `SC`{.Agda}.
<!--zh-->
表的描述是全定义性、定义域条件与十条子句的合取。全定义性说键集中的每个键都有条目，定义域条件说每个条目的键都在键集中。读法 `tableAt-out`{.Agda} 把合取拆开。这两个条件分别命名为 `hTot`{.Agda} 与 `hOn`{.Agda}，子句则留在 `SC`{.Agda} 之内。
<!--ja-->
表の記述は、全域性、定義域の条件、十個の節の連言である。全域性は鍵の集合の各鍵に項目があることを述べ、定義域の条件は各項目の鍵が鍵の集合にあることを述べる。読み方 `tableAt-out`{.Agda} が連言を分解する。この二つの条件を `hTot`{.Agda}、`hOn`{.Agda} と名付け、節は `SC`{.Agda} の中に留める。
<!--/-->

```agda
    hTot = tableAt-out T w C E N γ hT .fst
    hOn = tableAt-out T w C E N γ hT .snd .fst
```

<!--en-->
Totality at the key of a formula `a`{.Agda} gives some value paired with that key in `Tv`{.Agda}. The key of `a`{.Agda} is in `Cv`{.Agda} by `CC.key-in`{.Agda}, so `Fr.total-out`{.Agda} applies. The value is only a sheaf existential: totality says that an entry exists, and it chooses none.
<!--zh-->
全定义性在公式 `a`{.Agda} 的键处给出某个在 `Tv`{.Agda} 中与该键配成对的取值。`a`{.Agda} 的键由 `CC.key-in`{.Agda} 在 `Cv`{.Agda} 中，所以 `Fr.total-out`{.Agda} 适用。取值只是层化存在量化：全定义性说条目存在，并不选出任何一个。
<!--ja-->
全域性は、論理式 `a`{.Agda} の鍵で、`Tv`{.Agda} においてその鍵と対になるある値を与える。`a`{.Agda} の鍵は `CC.key-in`{.Agda} により `Cv`{.Agda} にあるので、`Fr.total-out`{.Agda} が適用できる。値は層化存在量化にすぎない。全域性は項目が存在することを述べるだけで、どれも選ばない。
<!--/-->

```agda
    sub : ∀ {n} (a : Formula Ab n) → ∥ Σ[ y₁ ∶ S ] pr ((keyS W a) .fst) (y₁ .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    sub a = Fr.total-out hTot (keyS W a) (CC.key-in a)
```

<!--en-->
**Definition** (`Pinned`{.Agda}) A formula `ψ`{.Agda} is pinned when every value paired with its key in the table has the satisfaction set of `ψ`{.Agda} as underlying set. The statement fixes the underlying set only. It does not fix the constructibility proof carried by the value, nor the formula.
<!--zh-->
**定义** (`Pinned`{.Agda}) 公式 `ψ`{.Agda} 被固定，是指表中与它的键配成对的每个取值，其[底层]{.gloss}集合都是 `ψ`{.Agda} 的满足关系集。这条陈述只固定[底层]{.gloss}集合，既不固定取值所带的可构造性证明，也不固定公式。
<!--ja-->
**定義** (`Pinned`{.Agda}) 論理式 `ψ`{.Agda} が固定されているとは、表でその鍵と対になる各値の基礎となる集合が、`ψ`{.Agda} の充足集合であることをいう。この主張が固定するのは基礎となる集合だけであり、値が担う構成可能性の証明も、論理式も固定しない。
<!--/-->

```agda
  Pinned : ∀ {n} (ψ : Formula Ab n) → Type (ℓ-suc ℓ)
  Pinned ψ = (y : S) → pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
```

<!--en-->
**Lemma** (`pinned`{.Agda}) Every formula over the names is pinned. **Proof** This is the pinning theorem of `SatSoundC`{.Agda} at the key of `ψ`{.Agda}. The argument there is by recursion on the formula, with the closure of the set of keys supplying the keys of the immediate subformulas and totality supplying their values. The membership of the key of `ψ`{.Agda} in `Cv`{.Agda}, which starts the recursion, is `CC.key-in ψ`{.Agda}.
<!--zh-->
**引理** (`pinned`{.Agda}) 名字上的每条公式都被固定。**证明** 这就是 `SatSoundC`{.Agda} 的固定定理在 `ψ`{.Agda} 的键处的情形。那里的论证是对公式的递归，键集的封闭性供给直接子公式的键，全定义性供给它们的取值。启动这个递归所需的 `ψ`{.Agda} 的键属于 `Cv`{.Agda}，由 `CC.key-in ψ`{.Agda} 给出。
<!--ja-->
**補題** (`pinned`{.Agda}) 名前の上のすべての論理式は固定されている。**証明** これは `SatSoundC`{.Agda} の固定定理を `ψ`{.Agda} の鍵で用いたものである。そこでの論証は論理式についての再帰であり、鍵の集合の閉性が直接の部分論理式の鍵を、全域性がそれらの値を供給する。再帰を始めるために必要な、`ψ`{.Agda} の鍵が `Cv`{.Agda} に属することは、`CC.key-in ψ`{.Agda} が与える。
<!--/-->

```agda
  pinned : ∀ {n} (ψ : Formula Ab n) → Pinned ψ
  pinned ψ = SC.pinned ψ (CC.key-in ψ)
```

<!--en-->
**Lemma** (`C-out`{.Agda}) Every member of the set of keys is a canonical code: if `c`{.Agda} is in `Cv`{.Agda}, then `c`{.Agda} is in `AllCodes W`{.Agda}. **Proof** By the shape half, `c`{.Agda} is merely the key of a formula `ψ`{.Agda}, with an equation `e`{.Agda}. The goal is a membership proposition, so `recΩ`{.Agda} eliminates the sheaf existential, and transporting along `e`{.Agda} reduces the goal to `key∈AllCodes W ψ`{.Agda}.
<!--zh-->
**引理** (`C-out`{.Agda}) 键集的每个成员都是典范的码：若 `c`{.Agda} 在 `Cv`{.Agda} 中，则 `c`{.Agda} 在 `AllCodes W`{.Agda} 中。**证明** 由形状部分，`c`{.Agda} 仅仅是某条公式 `ψ`{.Agda} 的键，附带等式 `e`{.Agda}。目标是成员关系命题，所以 `recΩ`{.Agda} 消去层化存在量化，沿 `e`{.Agda} 传输后，目标归结为 `key∈AllCodes W ψ`{.Agda}。
<!--ja-->
**補題** (`C-out`{.Agda}) 鍵の集合の各要素は正準な符号である。すなわち `c`{.Agda} が `Cv`{.Agda} にあれば、`c`{.Agda} は `AllCodes W`{.Agda} にある。**証明** 形の部分により、`c`{.Agda} は単にある論理式 `ψ`{.Agda} の鍵であり、等式 `e`{.Agda} が付随する。ゴールは帰属の命題なので、`recΩ`{.Agda} が層化存在量化を除去し、`e`{.Agda} に沿って輸送すると、ゴールは `key∈AllCodes W ψ`{.Agda} に帰着する。
<!--/-->

```agda
  C-out : (c : S) → c .fst ∈ᵗ Cv → c .fst ∈ᵗ (AllCodes W) .fst
  C-out c c∈ = recΩ (c .fst ∈ (AllCodes W) .fst)
    (λ { (k , ψ , e) → subst (λ u → u ∈ᵗ (AllCodes W) .fst) (sym e) (key∈AllCodes W ψ) })
    (CS.key-out c c∈)
```

<!--en-->
**Lemma** (`C-in`{.Agda}) Conversely, every canonical code is in the set of keys. **Proof** A member of `AllCodes W`{.Agda} is merely the key of a formula `ψ`{.Agda}, by `AllCodes-out`{.Agda}, and `CC.key-in ψ`{.Agda} puts that key in `Cv`{.Agda}. The witness is again used only to prove a membership, so no formula is chosen.
<!--zh-->
**引理** (`C-in`{.Agda}) 反过来，每个典范的码都在键集中。**证明** 由 `AllCodes-out`{.Agda}，`AllCodes W`{.Agda} 的成员仅仅是某条公式 `ψ`{.Agda} 的键，`CC.key-in ψ`{.Agda} 把这个键放进 `Cv`{.Agda}。见证同样只用来证明一个成员关系，所以没有选取任何公式。
<!--ja-->
**補題** (`C-in`{.Agda}) 逆に、正準な符号はすべて鍵の集合にある。**証明** `AllCodes-out`{.Agda} により、`AllCodes W`{.Agda} の要素は単にある論理式 `ψ`{.Agda} の鍵であり、`CC.key-in ψ`{.Agda} がその鍵を `Cv`{.Agda} に入れる。証人はここでも帰属を証明するためだけに使われ、論理式は選ばれない。
<!--/-->

```agda
  C-in : (c : S) → c .fst ∈ᵗ (AllCodes W) .fst → c .fst ∈ᵗ Cv
  C-in c c∈ = recΩ (c .fst ∈ Cv)
    (λ { (k , ψ , e) → subst (λ u → u ∈ᵗ Cv) (sym e) (CC.key-in ψ) })
    (AllCodes-out W c c∈)
```

<!--en-->
**Lemma** (`E-out`{.Agda}) A pair in the tower is merely a standard entry: there are `k`{.Agda} with `n`{.Agda} equal to `# k`{.Agda}, and `F`{.Agda} equal to the underlying set of `envSet W k`{.Agda}, the set of environments of length `k`{.Agda} over `W`{.Agda}. This is the outward tower reading `TR.entry-out`{.Agda}. The lemma chooses no length, and it does not say that an arbitrary member of the tower is a pair.
<!--zh-->
**引理** (`E-out`{.Agda}) 塔中的有序对仅仅是一个标准条目：存在 `k`{.Agda}，使 `n`{.Agda} 等于 `# k`{.Agda}，且 `F`{.Agda} 等于 `envSet W k`{.Agda} 的[底层]{.gloss}集合，后者是 `W`{.Agda} 上长度为 `k`{.Agda} 的环境之集。这就是向外的塔读取 `TR.entry-out`{.Agda}。引理没有选取长度，也没有说塔的任意成员都是有序对。
<!--ja-->
**補題** (`E-out`{.Agda}) 塔の中の対は単に標準項目である。すなわち `n`{.Agda} が `# k`{.Agda} に等しく、`F`{.Agda} が `envSet W k`{.Agda} の基礎となる集合、つまり `W`{.Agda} 上の長さ `k`{.Agda} の環境の集合に等しいような `k`{.Agda} が存在する。これは外向きの塔の読み取り `TR.entry-out`{.Agda} である。補題は長さを選ばず、塔の任意の要素が対であるとも述べない。
<!--/-->

```agda
  E-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev
        → ∥ Σ[ k ∶ ℕ ] ((n .fst ≡ # k) × (F .fst ≡ (envSet W k) .fst)) ∥♯[ ℓ ]
  E-out = TR.entry-out
```

<!--en-->
**Lemma** (`E-in`{.Agda}) Conversely, for each `k`{.Agda} the standard entry, the pair of `# k`{.Agda} and the set of environments of length `k`{.Agda}, belongs to the tower. This is the inward tower reading `TR.entry-in`{.Agda}, and it needs no sheaf existential.
<!--zh-->
**引理** (`E-in`{.Agda}) 反过来，对每个 `k`{.Agda}，标准条目，即 `# k`{.Agda} 与长度为 `k`{.Agda} 的环境之集所成的有序对，属于塔。这就是向内的塔读取 `TR.entry-in`{.Agda}，它不需要层化存在量化。
<!--ja-->
**補題** (`E-in`{.Agda}) 逆に、各 `k`{.Agda} について、標準項目、すなわち `# k`{.Agda} と長さ `k`{.Agda} の環境の集合の対は塔に属する。これは内向きの塔の読み取り `TR.entry-in`{.Agda} であり、層化存在量化を必要としない。
<!--/-->

```agda
  E-in : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
  E-in = TR.entry-in
```

<!--en-->
**Lemma** (`T-out`{.Agda}) An entry `pr x y`{.Agda} of the table has a canonical key and records the uniform satisfaction there: `x`{.Agda} is in `AllCodes W`{.Agda} by some `mx`{.Agda}, and `y`{.Agda} has the underlying set of `Table.val W W x mx`{.Agda}. **Proof** The entry is only known to be a member of the table, so we first collect what is merely true of it. Then both components of the conclusion, being propositions, are read off from that record.
<!--zh-->
**引理** (`T-out`{.Agda}) 表的条目 `pr x y`{.Agda} 的键是典范的，并且在那里记录一致满足关系：`x`{.Agda} 经某个 `mx`{.Agda} 属于 `AllCodes W`{.Agda}，且 `y`{.Agda} 的[底层]{.gloss}集合就是 `Table.val W W x mx`{.Agda} 的[底层]{.gloss}集合。**证明** 我们只知道这个条目是表的成员，所以先收集关于它仅仅成立的事实，再由这份记录读出结论的两个分量，它们都是命题。
<!--ja-->
**補題** (`T-out`{.Agda}) 表の項目 `pr x y`{.Agda} の鍵は正準であり、そこで一様な充足関係を記録する。すなわち `x`{.Agda} はある `mx`{.Agda} により `AllCodes W`{.Agda} に属し、`y`{.Agda} の基礎となる集合は `Table.val W W x mx`{.Agda} の基礎となる集合である。**証明** この項目が表の要素であることしか分かっていないので、まずそれについて単に成り立つことを集める。結論の二つの成分は命題なので、その記録から読み取れる。
<!--/-->

```agda
  T-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ Tv
        → Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (y .fst ≡ (Table.val W W x mx) .fst)
  T-out x y h = mx , eqv
    where
```

<!--en-->
The record is a formula `ψ`{.Agda} of some arity `k`{.Agda}, with `x`{.Agda} the key of `ψ`{.Agda} and `y`{.Agda} the satisfaction set of `ψ`{.Agda}.
<!--zh-->
这份记录是某个元数 `k`{.Agda} 的公式 `ψ`{.Agda}，满足 `x`{.Agda} 是 `ψ`{.Agda} 的键，`y`{.Agda} 是 `ψ`{.Agda} 的满足关系集。
<!--ja-->
その記録は、あるアリティ `k`{.Agda} の論理式 `ψ`{.Agda} であって、`x`{.Agda} が `ψ`{.Agda} の鍵であり、`y`{.Agda} が `ψ`{.Agda} の充足集合であるというものである。
<!--/-->

```agda
    Info : Type (ℓ-suc ℓ)
    Info = Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula Ab k ] ((x .fst ≡ (keyS W ψ) .fst) × (y .fst ≡ (SatW ψ) .fst))
```

<!--en-->
Suppose the pair `pr x y`{.Agda} equals `pr c y'`{.Agda} for a key `c`{.Agda} in `Cv`{.Agda}. By the shape half, `c`{.Agda} is merely the key of some formula, so the record is obtained under the sheaf existential by `map♯`{.Agda}, applying the function `atKey`{.Agda} to that formula.
<!--zh-->
设有序对 `pr x y`{.Agda} 等于 `pr c y'`{.Agda}，其中 `c`{.Agda} 是 `Cv`{.Agda} 中的键。由形状部分，`c`{.Agda} 仅仅是某条公式的键，所以用 `map♯`{.Agda} 在层化存在量化之下取得这份记录，即把函数 `atKey`{.Agda} 作用于那条公式。
<!--ja-->
対 `pr x y`{.Agda} が、`Cv`{.Agda} の鍵 `c`{.Agda} についての `pr c y'`{.Agda} に等しいとする。形の部分により、`c`{.Agda} は単にある論理式の鍵なので、`map♯`{.Agda} によって層化存在量化の下で記録を得る。すなわち関数 `atKey`{.Agda} をその論理式に適用する。
<!--/-->

```agda
    fromCode : (c y' : S) → pr (x .fst) (y .fst) ≡ pr (c .fst) (y' .fst)
             → c .fst ∈ᵗ Cv → ∥ Info ∥♯[ ℓ ]
    fromCode c y' ee' c∈ = map♯ atKey (CS.key-out c c∈)
```

<!--en-->
For a formula `ψ`{.Agda} with key equation `e`{.Agda}, the injectivity of pairing, `pr-inj`{.Agda}, applied to the equation of the two pairs shows that `x`{.Agda} is the key of `ψ`{.Agda}. Pinning then gives the second half of the record, after the membership of the pair is transported along that equation.
<!--zh-->
对带有键等式 `e`{.Agda} 的公式 `ψ`{.Agda}，把有序对的单射性 `pr-inj`{.Agda} 用于两个有序对的等式，就得到 `x`{.Agda} 是 `ψ`{.Agda} 的键。把有序对的成员关系沿该等式传输之后，固定性给出记录的后一半。
<!--ja-->
鍵の等式 `e`{.Agda} をもつ論理式 `ψ`{.Agda} について、二つの対の等式に対の単射性 `pr-inj`{.Agda} を適用すると、`x`{.Agda} が `ψ`{.Agda} の鍵であることが分かる。対の帰属をその等式に沿って輸送すれば、固定性が記録の後半を与える。
<!--/-->

```agda
      where
      atKey : Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula Ab k ] (c .fst ≡ (keyS W ψ) .fst) → Info
      atKey (k , ψ , e) = k , ψ , qx , pinned ψ y (subst (λ u → pr u (y .fst) ∈ᵗ Tv) qx h)
```

<!--en-->
The equation `qx`{.Agda} that `x`{.Agda} is the key of `ψ`{.Agda} is the first component of `pr-inj`{.Agda}, composed with `e`{.Agda}.
<!--zh-->
`x`{.Agda} 是 `ψ`{.Agda} 的键的等式 `qx`{.Agda}，是 `pr-inj`{.Agda} 的第一分量与 `e`{.Agda} 的复合。
<!--ja-->
`x`{.Agda} が `ψ`{.Agda} の鍵であるという等式 `qx`{.Agda} は、`pr-inj`{.Agda} の第一成分と `e`{.Agda} の合成である。
<!--/-->

```agda
        where
        qx : x .fst ≡ (keyS W ψ) .fst
        qx = pr-inj ee' .fst ∙ e
```

<!--en-->
It remains to find the key set member behind the entry. The on-domain condition `hOn`{.Agda} applies to the entry itself, which is an element of `S`{.Agda} by `down`{.Agda}. It gives merely a pair `c`{.Agda}, `y'`{.Agda} equal to the entry, with `c`{.Agda} in `Cv`{.Agda}, and `bind♯`{.Agda} continues with `fromCode`{.Agda}. The result `info`{.Agda} is the record under a sheaf existential.
<!--zh-->
还要找到这个条目背后的键集成员。定义域条件 `hOn`{.Agda} 适用于条目本身，它由 `down`{.Agda} 成为 `S`{.Agda} 的元素。它给出：仅仅存在与该条目相等的有序对 `c`{.Agda}、`y'`{.Agda}，且 `c`{.Agda} 在 `Cv`{.Agda} 中，`bind♯`{.Agda} 再以 `fromCode`{.Agda} 接续。结果 `info`{.Agda} 是层化存在量化之下的记录。
<!--ja-->
残るのは、この項目の背後にある鍵の集合の要素を見つけることである。定義域の条件 `hOn`{.Agda} は項目自身に適用でき、項目は `down`{.Agda} により `S`{.Agda} の要素になる。それは、項目に等しい対 `c`{.Agda}、`y'`{.Agda} で `c`{.Agda} が `Cv`{.Agda} にあるものが単に存在することを与え、`bind♯`{.Agda} が `fromCode`{.Agda} で継続する。結果 `info`{.Agda} は、層化存在量化の下にある記録である。
<!--/-->

```agda
    info : ∥ Info ∥♯[ ℓ ]
    info = bind♯ (Fr.onC-out hOn (down (lookup T γ) (pr (x .fst) (y .fst)) h) h)
      (λ { (c , y' , (ee , c∈)) → fromCode c y' ee c∈ })
```

<!--en-->
The first component of the conclusion is a membership. The record places `x`{.Agda} at the key of `ψ`{.Agda}, and that key is canonical by `key∈AllCodes W ψ`{.Agda}. Since the goal is a membership proposition, `recΩ`{.Agda} eliminates `info`{.Agda}.
<!--zh-->
结论的第一个分量是成员关系。记录把 `x`{.Agda} 放在 `ψ`{.Agda} 的键处，而这个键由 `key∈AllCodes W ψ`{.Agda} 是典范的。目标是成员关系命题，所以 `recΩ`{.Agda} 消去 `info`{.Agda}。
<!--ja-->
結論の第一成分は帰属である。記録は `x`{.Agda} を `ψ`{.Agda} の鍵に置き、その鍵は `key∈AllCodes W ψ`{.Agda} により正準である。ゴールは帰属の命題なので、`recΩ`{.Agda} が `info`{.Agda} を除去する。
<!--/-->

```agda
    mx : x .fst ∈ᵗ (AllCodes W) .fst
    mx = recΩ (x .fst ∈ (AllCodes W) .fst)
      (λ { (k , ψ , qx , _) → subst (λ u → u ∈ᵗ (AllCodes W) .fst) (sym qx) (key∈AllCodes W ψ) })
      info
```

<!--en-->
The second component is an equation of underlying sets, a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} eliminates `info`{.Agda} again. The record says that `y`{.Agda} is the satisfaction set of `ψ`{.Agda}, and `val-at`{.Agda} says that the uniform satisfaction at the key of `ψ`{.Agda} is the same set. Composing the two equations gives the claim. No formula and no value is chosen along the way.
<!--zh-->
第二个分量是[底层]{.gloss}集合的等式，由 `nullPath`{.Agda} 它是零化命题，所以 `rec♯`{.Agda} 再次消去 `info`{.Agda}。记录说 `y`{.Agda} 是 `ψ`{.Agda} 的满足关系集，而 `val-at`{.Agda} 说一致满足关系在 `ψ`{.Agda} 的键处是同一个集合。把两个等式复合，便得到结论。这一过程没有选取任何公式或取值。
<!--ja-->
第二成分は基礎となる集合の等式であり、`nullPath`{.Agda} によって零化命題なので、`rec♯`{.Agda} が再び `info`{.Agda} を除去する。記録は `y`{.Agda} が `ψ`{.Agda} の充足集合であると述べ、`val-at`{.Agda} は `ψ`{.Agda} の鍵での一様な充足関係が同じ集合であると述べる。二つの等式を合成すれば主張が得られる。途中で論理式も値も選ばれない。
<!--/-->

```agda
    eqv : y .fst ≡ (Table.val W W x mx) .fst
    eqv = rec♯ (Path♯ (y .fst) ((Table.val W W x mx) .fst)) (nullPath _ _)
      (λ { (k , ψ , qx , qy) → qy ∙ sym (cong (λ p → p .fst) (val-at W W ψ x mx qx)) })
      info
```

<!--en-->
**Lemma** (`T-in`{.Agda}) Conversely, every canonical code `x`{.Agda} has its entry: the pair of `x`{.Agda} and the uniform satisfaction value at `x`{.Agda} belongs to the table. **Proof** The code `x`{.Agda} is merely the key of a formula `ψ`{.Agda}, by `AllCodes-out`{.Agda}, and `sub ψ`{.Agda} gives merely some value `y`{.Agda} paired with that key in `Tv`{.Agda}. Both eliminations are into a membership proposition, so they may be nested. The entry `my`{.Agda} is the pair of the key of `ψ`{.Agda} and `y`{.Agda}.
<!--zh-->
**引理** (`T-in`{.Agda}) 反过来，每个典范的码 `x`{.Agda} 都有它的条目：`x`{.Agda} 与一致满足关系在 `x`{.Agda} 处的取值所成的有序对属于表。**证明** 由 `AllCodes-out`{.Agda}，码 `x`{.Agda} 仅仅是某条公式 `ψ`{.Agda} 的键，而 `sub ψ`{.Agda} 给出：仅仅存在某个取值 `y`{.Agda}，在 `Tv`{.Agda} 中与该键配成对。两次消去的目标都是成员关系命题，所以可以嵌套。条目 `my`{.Agda} 是 `ψ`{.Agda} 的键与 `y`{.Agda} 的有序对。
<!--ja-->
**補題** (`T-in`{.Agda}) 逆に、正準な符号 `x`{.Agda} にはすべて項目がある。すなわち `x`{.Agda} と、`x`{.Agda} での一様な充足関係の値の対は、表に属する。**証明** `AllCodes-out`{.Agda} により、符号 `x`{.Agda} は単にある論理式 `ψ`{.Agda} の鍵であり、`sub ψ`{.Agda} は、`Tv`{.Agda} でその鍵と対になるある値 `y`{.Agda} が単に存在することを与える。二つの除去はどちらも帰属の命題へのものなので、入れ子にできる。項目 `my`{.Agda} は、`ψ`{.Agda} の鍵と `y`{.Agda} の対である。
<!--/-->

```agda
  T-in : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → pr (x .fst) ((Table.val W W x mx) .fst) ∈ᵗ Tv
  T-in x mx = recΩ (pr (x .fst) ((Table.val W W x mx) .fst) ∈ Tv)
    (λ { (k , ψ , e) → recΩ (pr (x .fst) ((Table.val W W x mx) .fst) ∈ Tv)
      (λ { (y , my) →
        subst (λ u → u ∈ᵗ Tv)
```

<!--en-->
Pinning identifies `y`{.Agda} with the satisfaction set of `ψ`{.Agda}, and `val-at`{.Agda} identifies the uniform satisfaction value with the same set. Hence `y`{.Agda} and the value have the same underlying set, and `cong₂ pr`{.Agda} turns this, together with the equation of the keys, into an equation of pairs. Transporting `my`{.Agda} along it gives the wanted membership.
<!--zh-->
固定性把 `y`{.Agda} 等同于 `ψ`{.Agda} 的满足关系集，`val-at`{.Agda} 把一致满足关系的取值等同于同一个集合。于是 `y`{.Agda} 与该取值有相同的[底层]{.gloss}集合，`cong₂ pr`{.Agda} 把这一点连同键的等式变成有序对的等式。沿它传输 `my`{.Agda}，就得到所要的成员关系。
<!--ja-->
固定性は `y`{.Agda} を `ψ`{.Agda} の充足集合と同一視し、`val-at`{.Agda} は一様な充足関係の値を同じ集合と同一視する。したがって `y`{.Agda} とその値は同じ基礎となる集合をもち、`cong₂ pr`{.Agda} はこれを鍵の等式とあわせて対の等式にする。それに沿って `my`{.Agda} を輸送すれば、求める帰属が得られる。
<!--/-->

```agda
          (cong₂ pr (sym e) (pinned ψ y my ∙ sym (cong (λ p → p .fst) (val-at W W ψ x mx e))))
          my })
      (sub ψ) })
    (AllCodes-out W x mx)
```

</div>
</details>

<!--en-->
## Completeness

Soundness reads facts off a satisfied description. Completeness goes the other way: when the positions hold the canonical objects, the description is satisfied. The position `w`{.Agda} holds `W`{.Agda}, the position `T`{.Agda} holds the graph `SatGraph.pairs W`{.Agda} of the uniform satisfaction, the position `C`{.Agda} holds `AllCodes W`{.Agda}, the position `E`{.Agda} holds the tower `Tower.tower W`{.Agda}, and the tag positions hold their numerals. The equations `qw`{.Agda}, `qT`{.Agda}, `qC`{.Agda} and `qE`{.Agda} are hypotheses of the module `SatHolds`{.Agda}. They are not recovered from the bounded clauses.

The tower and the key set satisfy their descriptions by earlier results, `TowerHolds`{.Agda} and `CodesHolds`{.Agda}. What remains is `tableAt`{.Agda}. The pinned-recursion chapter derives it, in `SatHoldsC`{.Agda}, from four canonical facts about a table and a set of keys, and the module `SatHolds`{.Agda} establishes those four facts for the graph and the set `AllCodes W`{.Agda}.
<!--zh-->
## 完备性

可靠性从被满足的描述中读出事实。完备性则反过来：当各位置保存典范对象时，描述被满足。位置 `w`{.Agda} 保存 `W`{.Agda}，位置 `T`{.Agda} 保存一致满足关系的图 `SatGraph.pairs W`{.Agda}，位置 `C`{.Agda} 保存 `AllCodes W`{.Agda}，位置 `E`{.Agda} 保存塔 `Tower.tower W`{.Agda}，标签位置保存各自的数码。等式 `qw`{.Agda}、`qT`{.Agda}、`qC`{.Agda} 与 `qE`{.Agda} 是模块 `SatHolds`{.Agda} 的假设，并不是从有界子句中恢复出来的。

塔与键集满足各自描述，这由前面的结果 `TowerHolds`{.Agda} 与 `CodesHolds`{.Agda} 给出。剩下的是 `tableAt`{.Agda}。固定递归一章在 `SatHoldsC`{.Agda} 中由关于表和键集的四条典范事实推出它，模块 `SatHolds`{.Agda} 则对图与集合 `AllCodes W`{.Agda} 证明这四条事实。
<!--ja-->
## 完全性

健全性は、充足された記述から事実を読み取る。完全性はその逆で、各位置が正準な対象を保持するとき、記述が充足されることを述べる。位置 `w`{.Agda} は `W`{.Agda} を、位置 `T`{.Agda} は一様な充足関係のグラフ `SatGraph.pairs W`{.Agda} を、位置 `C`{.Agda} は `AllCodes W`{.Agda} を、位置 `E`{.Agda} は塔 `Tower.tower W`{.Agda} を保持し、タグの位置はそれぞれの数項を保持する。等式 `qw`{.Agda}、`qT`{.Agda}、`qC`{.Agda}、`qE`{.Agda} はモジュール `SatHolds`{.Agda} の仮定であり、有界な節から取り戻されるものではない。

塔と鍵の集合がそれぞれの記述を満たすことは、前の結果 `TowerHolds`{.Agda} と `CodesHolds`{.Agda} が与える。残るのは `tableAt`{.Agda} である。固定された再帰の章が、表と鍵の集合についての四つの正準な事実から、これを `SatHoldsC`{.Agda} で導く。モジュール `SatHolds`{.Agda} は、グラフと集合 `AllCodes W`{.Agda} についてその四つの事実を確立する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatHolds {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qT : (lookup T γ) .fst ≡ (SatGraph.pairs W) .fst)
  (qC : (lookup C γ) .fst ≡ (AllCodes W) .fst) (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst)
  (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
As in the soundness direction, the alphabet of `W`{.Agda} names its members and codes formulas over those names.
<!--zh-->
与可靠性方向一样，`W`{.Agda} 的字母表给它的元素取名，并给这些名字上的公式编码。
<!--ja-->
健全性の方向と同じく、`W`{.Agda} のアルファベットはその要素に名前を付け、その名前の上の論理式を符号化する。
<!--/-->

```agda
  open Alphabet W
```

<!--en-->
The bridge again supplies `SatW`{.Agda}. Only the table and the set of keys need names for their underlying sets here. The tower enters only through `qE`{.Agda}.
<!--zh-->
桥接模块再次提供 `SatW`{.Agda}。这里只有表和键集需要给它们的[底层]{.gloss}集合命名，塔只通过 `qE`{.Agda} 进入。
<!--ja-->
橋渡しのモジュールは、ここでも `SatW`{.Agda} を与える。名前を付ける必要があるのは表と鍵の集合の基礎となる集合だけであり、塔は `qE`{.Agda} を通してのみ入る。
<!--/-->

```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
```

<!--en-->
**Lemma** (`val≡`{.Agda}) An entry of the table at the key of a formula `ψ`{.Agda} records the satisfaction set of `ψ`{.Agda}. **Proof** The pair belongs to the graph `SatGraph.pairs W`{.Agda} by `qT`{.Agda}, so `SatGraph.pairs-out`{.Agda} reads it as an entry of the uniform satisfaction, whose second component has the underlying set of the value `SatGraph.valOf`{.Agda} there. Then `val-at`{.Agda} identifies that value at the key of `ψ`{.Agda} with `SatW ψ`{.Agda}. Three equations of underlying sets are composed.
<!--zh-->
**引理** (`val≡`{.Agda}) 表在公式 `ψ`{.Agda} 的键处的条目记录 `ψ`{.Agda} 的满足关系集。**证明** 由 `qT`{.Agda}，这个有序对属于图 `SatGraph.pairs W`{.Agda}，所以 `SatGraph.pairs-out`{.Agda} 把它读成一致满足关系的一个条目，其第二分量的[底层]{.gloss}集合就是那里的取值 `SatGraph.valOf`{.Agda} 的[底层]{.gloss}集合。然后 `val-at`{.Agda} 把这个取值在 `ψ`{.Agda} 的键处等同于 `SatW ψ`{.Agda}。三个[底层]{.gloss}集合的等式复合在一起。
<!--ja-->
**補題** (`val≡`{.Agda}) 論理式 `ψ`{.Agda} の鍵での表の項目は、`ψ`{.Agda} の充足集合を記録する。**証明** 対は `qT`{.Agda} によりグラフ `SatGraph.pairs W`{.Agda} に属するので、`SatGraph.pairs-out`{.Agda} がそれを一様な充足関係の項目として読み、その第二成分の基礎となる集合は、そこでの値 `SatGraph.valOf`{.Agda} の基礎となる集合である。次に `val-at`{.Agda} が、`ψ`{.Agda} の鍵でのその値を `SatW ψ`{.Agda} と同一視する。基礎となる集合の三つの等式が合成される。
<!--/-->

```agda
    val≡ : ∀ {n} (ψ : Formula Ab n) (c y : S) → c .fst ≡ (keyS W ψ) .fst
         → pr (c .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
    val≡ ψ c y qc h =
      let p = SatGraph.pairs-out W c y (subst (λ u → pr (c .fst) (y .fst) ∈ᵗ u) qT h)
      in p .snd ∙ cong (λ p → p .fst) (SatGraph.valOf≡ W c (p .fst)) ∙ cong (λ p → p .fst) (val-at W W ψ c (p .fst) qc)
```

<!--en-->
**Lemma** (`decode`{.Agda}) A member `c`{.Agda} of the set of keys that is the pair of a numeral `# n`{.Agda} and a set `z`{.Agda} has `z`{.Agda} merely the code of a formula of arity `n`{.Agda}. **Proof** The equation `qC`{.Agda} moves the membership of `c`{.Agda} from `Cv`{.Agda} to `AllCodes W`{.Agda}, and `Match.decodeAll`{.Agda}, proved in the pinned-recursion chapter, reads the code back. The result stays a sheaf existential: no decoder is defined.
<!--zh-->
**引理** (`decode`{.Agda}) 键集的成员 `c`{.Agda} 若是数码 `# n`{.Agda} 与集合 `z`{.Agda} 的有序对，则 `z`{.Agda} 仅仅是某条元数为 `n`{.Agda} 的公式的码。**证明** 等式 `qC`{.Agda} 把 `c`{.Agda} 的成员关系从 `Cv`{.Agda} 搬到 `AllCodes W`{.Agda}，固定递归一章证明的 `Match.decodeAll`{.Agda} 再读回这个码。结果仍是层化存在量化：没有定义任何解码函数。
<!--ja-->
**補題** (`decode`{.Agda}) 鍵の集合の要素 `c`{.Agda} が数項 `# n`{.Agda} と集合 `z`{.Agda} の対であるなら、`z`{.Agda} は単にアリティ `n`{.Agda} のある論理式の符号である。**証明** 等式 `qC`{.Agda} が `c`{.Agda} の帰属を `Cv`{.Agda} から `AllCodes W`{.Agda} へ移し、固定された再帰の章で証明された `Match.decodeAll`{.Agda} が符号を読み戻す。結果は層化存在量化のままであり、復号の関数は定義されない。
<!--/-->

```agda
    decode : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
           → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
    decode c c∈ = Match.decodeAll W c (subst (λ u → c .fst ∈ᵗ u) qC c∈)
```

<!--en-->
**Lemma** (`tot`{.Agda}) Every member of the set of keys has an entry. **Proof** By `qC`{.Agda} the key is in `AllCodes W`{.Agda}, so the uniform satisfaction has a value `SatGraph.valOf`{.Agda} there. `SatGraph.pairs-in`{.Agda} puts the pair of the key and the value in the graph, and `qT`{.Agda} moves it into `Tv`{.Agda}. The conclusion is introduced with `∣_∣♯`{.Agda}, as totality demands a sheaf existential.
<!--zh-->
**引理** (`tot`{.Agda}) 键集的每个成员都有条目。**证明** 由 `qC`{.Agda}，键在 `AllCodes W`{.Agda} 中，所以一致满足关系在那里有取值 `SatGraph.valOf`{.Agda}。`SatGraph.pairs-in`{.Agda} 把键与取值的有序对放进图中，`qT`{.Agda} 再把它搬进 `Tv`{.Agda}。结论用 `∣_∣♯`{.Agda} 引入，因为全定义性要求的是层化存在量化。
<!--ja-->
**補題** (`tot`{.Agda}) 鍵の集合のすべての要素には項目がある。**証明** `qC`{.Agda} により鍵は `AllCodes W`{.Agda} にあるので、一様な充足関係はそこで値 `SatGraph.valOf`{.Agda} をもつ。`SatGraph.pairs-in`{.Agda} が鍵と値の対をグラフに入れ、`qT`{.Agda} がそれを `Tv`{.Agda} に移す。全域性は層化存在量化を要求するので、結論は `∣_∣♯`{.Agda} で導入する。
<!--/-->

```agda
    tot : (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ y ∶ S ] pr (c .fst) (y .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    tot c c∈ =
      let mx = subst (λ u → c .fst ∈ᵗ u) qC c∈
      in ∣ SatGraph.valOf W c mx , subst (λ u → pr (c .fst) ((SatGraph.valOf W c mx) .fst) ∈ᵗ u) (sym qT) (SatGraph.pairs-in W c mx) ∣♯
```

<!--en-->
**Lemma** (`onc`{.Agda}) Every entry of the table is the pair of a key in the set of keys and a value. **Proof** The graph knows the shape of its members: by `qT`{.Agda} and `SatGraph.pairs-shape`{.Agda}, an entry `e`{.Agda} is merely the pair of some canonical code `x`{.Agda} and the value `SatGraph.valOf`{.Agda} at `x`{.Agda}. The equation `qC`{.Agda} moves `x`{.Agda} into `Cv`{.Agda}, and `map♯`{.Agda} repackages the record.
<!--zh-->
**引理** (`onc`{.Agda}) 表的每个条目都是键集中的某个键与某个取值的有序对。**证明** 图知道它的成员的形状：由 `qT`{.Agda} 与 `SatGraph.pairs-shape`{.Agda}，条目 `e`{.Agda} 仅仅是某个典范的码 `x`{.Agda} 与 `x`{.Agda} 处的取值 `SatGraph.valOf`{.Agda} 所成的有序对。等式 `qC`{.Agda} 把 `x`{.Agda} 搬进 `Cv`{.Agda}，`map♯`{.Agda} 再重新打包这份记录。
<!--ja-->
**補題** (`onc`{.Agda}) 表のすべての項目は、鍵の集合の鍵と値の対である。**証明** グラフはその要素の形を知っている。`qT`{.Agda} と `SatGraph.pairs-shape`{.Agda} により、項目 `e`{.Agda} は単にある正準な符号 `x`{.Agda} と `x`{.Agda} での値 `SatGraph.valOf`{.Agda} の対である。等式 `qC`{.Agda} が `x`{.Agda} を `Cv`{.Agda} に移し、`map♯`{.Agda} が記録を詰め直す。
<!--/-->

```agda
    onc : (e : S) → e .fst ∈ᵗ Tv
        → ∥ Σ[ c ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (c .fst) (y .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
    onc e e∈ = map♯
      (λ { (x , mx , ee) → x , SatGraph.valOf W x mx , (ee , subst (λ u → x .fst ∈ᵗ u) (sym qC) mx) })
      (SatGraph.pairs-shape W e (subst (λ u → e .fst ∈ᵗ u) qT e∈))
```

<!--en-->
**Theorem** (`holds`{.Agda}) The graph satisfies the table description. This is `SatHoldsC.holds`{.Agda}, fed with the satisfaction of `towerAt`{.Agda} by the canonical tower, which `TowerHolds.holds`{.Agda} gives, and with the four facts `val≡`{.Agda}, `decode`{.Agda}, `tot`{.Agda} and `onc`{.Agda}. The ten clauses are proved there from the semantic bridges, and every sheaf existential consumed on the way is eliminated into the clause being proved.
<!--zh-->
**定理** (`holds`{.Agda}) 图满足表的描述。这就是 `SatHoldsC.holds`{.Agda}，它的输入是典范的塔满足 `towerAt`{.Agda} (由 `TowerHolds.holds`{.Agda} 给出)，以及四条事实 `val≡`{.Agda}、`decode`{.Agda}、`tot`{.Agda} 与 `onc`{.Agda}。十条子句在那里由语义桥接证明，沿途用到的每个层化存在量化，都被消去到正在证明的子句之中。
<!--ja-->
**定理** (`holds`{.Agda}) グラフは表の記述を満たす。これは `SatHoldsC.holds`{.Agda} であり、正準な塔が `towerAt`{.Agda} を満たすこと (`TowerHolds.holds`{.Agda} が与える) と、四つの事実 `val≡`{.Agda}、`decode`{.Agda}、`tot`{.Agda}、`onc`{.Agda} を入力とする。十個の節はそこで意味論的な橋渡しから証明され、途中で使う層化存在量化はどれも、証明中の節へ除去される。
<!--/-->

```agda
  holds : ⟨ γ ⊨ tableAt T w C E N ⟩♯
  holds = SatHoldsC.holds W T w C E N γ qw tg
    (TowerHolds.holds E w (N f0) γ W qw qE (tg f0)) val≡ decode tot onc
```

</div>
</details>

<!--en-->
## The three descriptions as one formula

The formula `satAt`{.Agda} states the three descriptions together. The tower component receives the tag position `N f0`{.Agda}, which `Tags`{.Agda} identifies with the numeral zero, the length of the base entry of the tower. The code and table components receive the whole family `N`{.Agda} of tag positions. Each component is a bounded formula, and a conjunction of bounded formulas is bounded.

The definition is opaque. Later chapters treat `satAt`{.Agda} as a single predicate and reach it only through the rules below, so that its long expansion never enters their goals.
<!--zh-->
## 三条描述合为一条公式

公式 `satAt`{.Agda} 把三条描述一起陈述出来。塔的部分取标签位置 `N f0`{.Agda}，`Tags`{.Agda} 把它等同于数码零，即塔的基条目的长度。键集与表的部分则取标签位置的整个族 `N`{.Agda}。每一部分都是有界公式，而有界公式的合取是有界的。

这个定义是不透明的。后面各章把 `satAt`{.Agda} 当作单一的谓词，只通过下面的规则使用它，这样它冗长的展开就不会进入它们的目标。
<!--ja-->
## 三つの記述を一つの論理式にする

論理式 `satAt`{.Agda} は三つの記述を一緒に述べる。塔の部分はタグの位置 `N f0`{.Agda} を受け取る。`Tags`{.Agda} はこれを数項零、すなわち塔の基底の項目の長さと同一視する。鍵の集合と表の部分は、タグの位置の族 `N`{.Agda} 全体を受け取る。各部分は有界な論理式であり、有界な論理式の連言は有界である。

この定義は opaque である。後の章は `satAt`{.Agda} を一つの述語として扱い、以下の規則を通してのみそれに触れる。そのため、長い展開がそれらのゴールに現れることはない。
<!--/-->

```agda
opaque
  satAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
  satAt T w C E N = towerAt E w (N f0) ∧̇ (codesAt C w E N ∧̇ tableAt T w C E N)
```

<!--en-->
The two rules below, and the certificate that the formula is bounded, are proved inside a block that unfolds `satAt`{.Agda}. There the conjunction is a product of the three descriptions, and both rules are the identity on proofs.
<!--zh-->
下面两条规则以及公式有界的证书，都在展开 `satAt`{.Agda} 的块中证明。在那里，合取是三条描述的积，两条规则作用于证明都是恒等。
<!--ja-->
以下の二つの規則と、論理式が有界であることの証明書は、`satAt`{.Agda} を展開するブロックの中で証明される。そこでは連言は三つの記述の積であり、どちらの規則も証明の上では恒等である。
<!--/-->

```agda
opaque
  unfolding satAt
```

<!--en-->
**Lemma** (`satAt-out`{.Agda}) A proof of `satAt`{.Agda} yields the three descriptions, each of which is exactly the hypothesis that `SatSound`{.Agda} needs. The projection adds no semantic conclusion and gives no equation with the canonical objects.
<!--zh-->
**引理** (`satAt-out`{.Agda}) `satAt`{.Agda} 的证明给出三条描述，其中每一条恰是 `SatSound`{.Agda} 所需的假设。这个投影不增加语义结论，也不给出与典范对象的等式。
<!--ja-->
**補題** (`satAt-out`{.Agda}) `satAt`{.Agda} の証明は三つの記述を与え、その各々が `SatSound`{.Agda} の必要とする仮定にちょうど一致する。この射影は意味論的な結論を何も加えず、正準な対象との等式も与えない。
<!--/-->

```agda
  satAt-out : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
            → ⟨ γ ⊨ satAt T w C E N ⟩♯
            → ⟨ γ ⊨ towerAt E w (N f0) ⟩♯ × (⟨ γ ⊨ codesAt C w E N ⟩♯ × ⟨ γ ⊨ tableAt T w C E N ⟩♯)
  satAt-out T w C E N γ h = h
```

<!--en-->
**Lemma** (`satAt-in`{.Agda}) Conversely, proofs of the three descriptions combine into a proof of `satAt`{.Agda}. The combination is purely conjunctive: each component must be supplied independently, and a table description cannot compensate for a missing tower or key set description.
<!--zh-->
**引理** (`satAt-in`{.Agda}) 反过来，三条描述的证明合成 `satAt`{.Agda} 的证明。这一合成纯粹是合取：每个部分都要独立提供，表的描述无法弥补缺少的塔或键集的描述。
<!--ja-->
**補題** (`satAt-in`{.Agda}) 逆に、三つの記述の証明は `satAt`{.Agda} の証明に合成される。合成は純粋に連言的であり、各部分は独立に与えなければならない。表の記述が、欠けた塔や鍵の集合の記述を補うことはできない。
<!--/-->

```agda
  satAt-in : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
           → ⟨ γ ⊨ towerAt E w (N f0) ⟩♯ → ⟨ γ ⊨ codesAt C w E N ⟩♯ → ⟨ γ ⊨ tableAt T w C E N ⟩♯
           → ⟨ γ ⊨ satAt T w C E N ⟩♯
  satAt-in T w C E N γ hE hC hT = hE , (hC , hT)
```

<!--en-->
**Theorem** (`Δ₀-satAt`{.Agda}) The description `satAt`{.Agda} is a Δ₀ formula: every quantifier in it is bounded. Like the certificates of its components, this classifies the shape of the formula only. It says nothing about which sets satisfy it, which is the content of the soundness and completeness results of this chapter.
<!--zh-->
**定理** (`Δ₀-satAt`{.Agda}) 描述 `satAt`{.Agda} 是 Δ₀ 公式：其中每个量词都有界。和它各部分的证书一样，这只是对公式形状的分类。它不涉及哪些集合满足这条公式，那是本章可靠性与完备性结果的内容。
<!--ja-->
**定理** (`Δ₀-satAt`{.Agda}) 記述 `satAt`{.Agda} は Δ₀ 論理式である。すなわち、その中のすべての量化子は有界である。各部分の証明書と同じく、これは論理式の形を分類するだけである。どの集合がそれを満たすかについては何も述べず、それは本章の健全性と完全性の結果の内容である。
<!--/-->

```agda
  Δ₀-satAt : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) → Δ₀ (satAt T w C E N)
```

<!--en-->
**Proof** Inside the block, `satAt`{.Agda} is the conjunction of its three components, so the constructor `δ-∧`{.Agda} for conjunctions combines the certificates that the preceding chapters proved for them: `Δ₀-towerAt`{.Agda} for the tower, `Δ₀-codesAt`{.Agda} for the set of keys and `Δ₀-tableAt`{.Agda} for the table. The long formula is not traversed again, and the opaque tower and table formulas are not unfolded.
<!--zh-->
**证明** 在这个块中，`satAt`{.Agda} 是它三个部分的合取，所以合取的构造子 `δ-∧`{.Agda} 把前面几章为这三部分证明的证书组合起来：塔的 `Δ₀-towerAt`{.Agda}、键集的 `Δ₀-codesAt`{.Agda} 与表的 `Δ₀-tableAt`{.Agda}。这条长公式不必再遍历一遍，不透明的塔公式与表公式也不必展开。
<!--ja-->
**証明** このブロックの中では、`satAt`{.Agda} は三つの部分の連言なので、連言の構成子 `δ-∧`{.Agda} が、前の諸章でそれらについて証明された証明書を組み合わせる。塔については `Δ₀-towerAt`{.Agda}、鍵の集合については `Δ₀-codesAt`{.Agda}、表については `Δ₀-tableAt`{.Agda} である。長い論理式をもう一度たどる必要はなく、opaque な塔と表の論理式も展開しない。
<!--/-->

```agda
  Δ₀-satAt T w C E N = δ-∧ (Δ₀-towerAt E w (N f0)) (δ-∧ (Δ₀-codesAt C w E N) (Δ₀-tableAt T w C E N))
```

<!--en-->
## Reading a satisfied description

A client that holds a proof of `satAt`{.Agda} should not have to unpack it and feed three hypotheses to `SatSound`{.Agda}. The module `SatRead`{.Agda} does this once. It takes the position `w`{.Agda} aligned with `W`{.Agda}, the calibrated tags and a proof `h`{.Agda} of `satAt`{.Agda}, and exports the six reading rules of soundness. Their conclusions keep the shapes proved above. The rules do not become blanket equations of sets, and they expose no chosen decoder or witness.
<!--zh-->
## 读取被满足的描述

持有 `satAt`{.Agda} 证明的使用者不应当每次都拆开它，再把三个假设交给 `SatSound`{.Agda}。模块 `SatRead`{.Agda} 把这件事做一次。它取与 `W`{.Agda} 对齐的位置 `w`{.Agda}、已校准的标签和 `satAt`{.Agda} 的证明 `h`{.Agda}，输出可靠性的六条读取规则。它们的结论保持上面所证明的形状，既不变成集合的一般等式，也不暴露任何选定的解码函数或见证。
<!--ja-->
## 充足された記述を読む

`satAt`{.Agda} の証明をもつ使い手が、そのたびにそれを開いて三つの仮定を `SatSound`{.Agda} に渡すべきではない。モジュール `SatRead`{.Agda} はそれを一度だけ行う。位置 `w`{.Agda} が `W`{.Agda} に揃っていること、校正されたタグ、`satAt`{.Agda} の証明 `h`{.Agda} を受け取り、健全性の六つの読み取り規則を輸出する。結論は上で証明した形のままである。規則は集合の一般的な等式にはならず、選ばれた復号関数や証人も露出しない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatRead {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N) (h : ⟨ γ ⊨ satAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The three pairs of rules compare three different things, and keeping their shapes apart prevents a stronger and unsupported uniqueness claim.

| Position | Outward | Inward |
| --- | --- | --- |
| Set of keys `C`{.Agda} | `C-out`{.Agda}: a member is a canonical code | `C-in`{.Agda}: a canonical code is a member |
| Tower `E`{.Agda} | `E-out`{.Agda}: a pair is merely a standard entry | `E-in`{.Agda}: each standard entry is a member |
| Table `T`{.Agda} | `T-out`{.Agda}: an entry is the uniform value at a canonical key | `T-in`{.Agda}: a canonical key has its uniform value as an entry |
: The six reading rules exported by `SatRead`{.Agda}

The module feeds the three projections of `h`{.Agda} to `SatSound`{.Agda} in a private submodule.
<!--zh-->
三对规则比较的是三种不同的东西，把它们的形状分开，可以避免提出更强而没有依据的唯一性断言。

| 位置 | 向外 | 向内 |
| --- | --- | --- |
| 键集 `C`{.Agda} | `C-out`{.Agda}：成员是典范的码 | `C-in`{.Agda}：典范的码是成员 |
| 塔 `E`{.Agda} | `E-out`{.Agda}：有序对仅仅是标准条目 | `E-in`{.Agda}：每个标准条目都是成员 |
| 表 `T`{.Agda} | `T-out`{.Agda}：条目是典范键处的一致取值 | `T-in`{.Agda}：典范键处的一致取值是条目 |
: `SatRead`{.Agda} 输出的六条读取规则

模块在一个私有子模块中把 `h`{.Agda} 的三个投影交给 `SatSound`{.Agda}。
<!--ja-->
三組の規則が比べているのは三つの異なるものであり、その形を分けておくことで、根拠のないより強い一意性の主張を避けられる。

| 位置 | 外向き | 内向き |
| --- | --- | --- |
| 鍵の集合 `C`{.Agda} | `C-out`{.Agda}：要素は正準な符号である | `C-in`{.Agda}：正準な符号は要素である |
| 塔 `E`{.Agda} | `E-out`{.Agda}：対は単に標準項目である | `E-in`{.Agda}：各標準項目は要素である |
| 表 `T`{.Agda} | `T-out`{.Agda}：項目は正準な鍵での一様な値である | `T-in`{.Agda}：正準な鍵での一様な値は項目である |
: `SatRead`{.Agda} が輸出する六つの読み取り規則

モジュールは、非公開の部分モジュールの中で `h`{.Agda} の三つの射影を `SatSound`{.Agda} に渡す。
<!--/-->

```agda
  private module SS = SatSound T w C E N γ W qw tg
            (satAt-out T w C E N γ h .fst) (satAt-out T w C E N γ h .snd .fst) (satAt-out T w C E N γ h .snd .snd)
```

<!--en-->
Only the six rules are exported. The private hypotheses and the intermediate results of `SatSound`{.Agda} stay inside.
<!--zh-->
只输出这六条规则，`SatSound`{.Agda} 的私有假设与中间结果留在内部。
<!--ja-->
輸出されるのはこの六つの規則だけである。`SatSound`{.Agda} の非公開の仮定と中間結果は内部に留まる。
<!--/-->

```agda
  open SS public using ( C-out; C-in; E-out; E-in; T-out; T-in )
```

</div>
</details>

<!--en-->
## The canonical objects satisfy the description

**Theorem** (`sat-complete`{.Agda}) If the position `w`{.Agda} holds `W`{.Agda}, the position `T`{.Agda} holds the graph of the uniform satisfaction, the position `C`{.Agda} holds the set `AllCodes W`{.Agda} and the position `E`{.Agda} holds the canonical tower, and the tags are correct, then the environment satisfies `satAt`{.Agda}. The four equations are input data. They are not recovered from `satAt`{.Agda}, and the theorem does not claim that every quadruple satisfying `satAt`{.Agda} is canonical in this strong sense.
<!--zh-->
## 典范对象满足这条描述

**定理** (`sat-complete`{.Agda}) 若位置 `w`{.Agda} 保存 `W`{.Agda}，位置 `T`{.Agda} 保存一致满足关系的图，位置 `C`{.Agda} 保存集合 `AllCodes W`{.Agda}，位置 `E`{.Agda} 保存典范的塔，并且标签正确，则该环境满足 `satAt`{.Agda}。这四个等式是输入数据，并不从 `satAt`{.Agda} 中恢复出来，定理也不断言每个满足 `satAt`{.Agda} 的四元组在这种强的意义下都是典范的。
<!--ja-->
## 正準な対象は記述を満たす

**定理** (`sat-complete`{.Agda}) 位置 `w`{.Agda} が `W`{.Agda} を、位置 `T`{.Agda} が一様な充足関係のグラフを、位置 `C`{.Agda} が集合 `AllCodes W`{.Agda} を、位置 `E`{.Agda} が正準な塔を保持し、タグが正しいなら、その環境は `satAt`{.Agda} を満たす。四つの等式は入力のデータである。それらは `satAt`{.Agda} から取り戻されるものではなく、定理は `satAt`{.Agda} を満たすすべての四つ組がこの強い意味で正準であるとは主張しない。
<!--/-->

```agda
sat-complete : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
             → (lookup w γ) .fst ≡ W .fst
             → (lookup T γ) .fst ≡ (SatGraph.pairs W) .fst
             → (lookup C γ) .fst ≡ (AllCodes W) .fst
             → (lookup E γ) .fst ≡ (Tower.tower W) .fst
```

<!--en-->
**Proof** The theorem reduces to `satAt-in`{.Agda}, so it remains to supply the three components. The tower component is `TowerHolds.holds`{.Agda}, which uses `qw`{.Agda}, `qE`{.Agda} and the tag zero.
<!--zh-->
**证明** 定理归结为 `satAt-in`{.Agda}，所以只需给出三个部分。塔的部分是 `TowerHolds.holds`{.Agda}，它用到 `qw`{.Agda}、`qE`{.Agda} 与标签零。
<!--ja-->
**証明** 定理は `satAt-in`{.Agda} に帰着するので、三つの部分を与えればよい。塔の部分は `TowerHolds.holds`{.Agda} であり、`qw`{.Agda}、`qE`{.Agda} とタグ零を用いる。
<!--/-->

```agda
             → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
sat-complete T w C E N γ W qw qT qC qE tg =
  satAt-in T w C E N γ
    (TowerHolds.holds E w (N f0) γ W qw qE (tg f0))
```

<!--en-->
The key set component is `CodesHolds.holds`{.Agda}, which uses `qw`{.Agda}, `qC`{.Agda}, `qE`{.Agda} and the tags.
<!--zh-->
键集的部分是 `CodesHolds.holds`{.Agda}，使用 `qw`{.Agda}、`qC`{.Agda}、`qE`{.Agda} 与标签。
<!--ja-->
鍵の集合の部分は `CodesHolds.holds`{.Agda} であり、`qw`{.Agda}、`qC`{.Agda}、`qE`{.Agda} とタグを用いる。
<!--/-->

```agda
    (CodesHolds.holds C w E N γ W qw qC qE tg)
```

<!--en-->
The table component is `SatHolds.holds`{.Agda}. It is the only component whose proof uses the semantic recursion, through the four facts established above.
<!--zh-->
表的部分是 `SatHolds.holds`{.Agda}。它是唯一证明用到语义递归的部分，经由上面确立的四条事实。
<!--ja-->
表の部分は `SatHolds.holds`{.Agda} である。これは、証明が意味論的再帰を用いる唯一の部分であり、上で確立した四つの事実を通してそれを用いる。
<!--/-->

```agda
    (SatHolds.holds T w C E N γ W qw qT qC qE tg)
```

<!--en-->
## Recap

The three descriptions of the tower, the set of keys and the table are faithful as one formula. If a candidate satisfies `satAt`{.Agda}, then its keys are the canonical codes, its tower pairs are the standard entries, and its table records the uniform satisfaction at every canonical code (`SatRead`{.Agda}). Conversely, the canonical objects satisfy `satAt`{.Agda} (`sat-complete`{.Agda}). The three descriptions are bounded, and so is their conjunction (`Δ₀-satAt`{.Agda}), so `satAt`{.Agda} can be evaluated in the constructible universe and compared with the hierarchy. Both directions need the position of the carrier and the tags to be calibrated, and neither asserts that a satisfying candidate is unique. The next chapter uses `satAt`{.Agda} to describe the definable power set of a stage by a bounded formula.
<!--zh-->
## 小结

塔、键集和表的三条描述作为一条公式是忠实的。若一个候选满足 `satAt`{.Agda}，则它的键是典范的码，它的塔中的有序对是标准条目，它的表在每个典范的码处记录一致满足关系 (`SatRead`{.Agda})。反过来，典范对象满足 `satAt`{.Agda} (`sat-complete`{.Agda})。三条描述都是有界的，它们的合取也是有界的 (`Δ₀-satAt`{.Agda})，所以 `satAt`{.Agda} 可以在可构造宇宙中求值，并同累积层级作比较。两个方向都要求载体的位置与标签已经校准，也都不断言满足条件的候选是唯一的。下一章用 `satAt`{.Agda} 以一条有界公式描述一个[层]{.term-ref #stage}的可定义幂集。
<!--ja-->
## まとめ

塔、鍵の集合、表の三つの記述は、一つの論理式としても忠実である。候補が `satAt`{.Agda} を満たすなら、その鍵は正準な符号であり、塔の対は標準項目であり、表はすべての正準な符号で一様な充足関係を記録する (`SatRead`{.Agda})。逆に、正準な対象は `satAt`{.Agda} を満たす (`sat-complete`{.Agda})。三つの記述は有界であり、その連言も有界である (`Δ₀-satAt`{.Agda}) ので、`satAt`{.Agda} は構成可能宇宙で評価でき、階層と比較できる。どちらの方向も、台の位置とタグが校正されていることを要求し、どちらも、条件を満たす候補が一意であるとは主張しない。次の章は `satAt`{.Agda} を用いて、[段階]{.term-ref #stage}の定義可能冪集合を有界な論理式で記述する。
<!--/-->
