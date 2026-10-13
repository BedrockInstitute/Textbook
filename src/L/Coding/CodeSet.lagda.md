```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The set of all formula codes
<!--zh-->
# 全体公式码之集
<!--ja-->
# すべての論理式の符号からなる集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter constructs the set `AllCodes`{.Agda}, whose members are exactly the keys, at every arity, of formulas over the members of a given constructible set. Its membership theorems pass between a key, its arity numeral and the decoded formula. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章构造集合 `AllCodes`{.Agda}，其成员恰是给定可构造集合的成员为常元的公式在每个元数下的键。其成员关系定理在键、其元数数码与解码所得的公式之间往返。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は集合 `AllCodes`{.Agda} を構成する。その要素は、与えられた構成可能集合の要素を定数とする論理式の、すべてのアリティにおける鍵にちょうど一致する。その所属に関する定理は、鍵、そのアリティの数項、復号された論理式の間を行き来する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.CodeSet {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; _⊨_ )
open import L.Recursion {ℓ} ds Ω♯r using ( smallDom )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ; ω-specL )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( tagAtL; tagAtL-adequate )
open import L.Coding.Closure {ℓ} Ω♯r using ( closedAt )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( key; keyL; codeL; key∈closure )
open import L.Coding.SubformulaClosure {ℓ} Ω♯r using ( clo; closureClosed )
open import L.Coding.CodeShape {ℓ} Ω♯r using ( shapedAt; closureShaped )
open import L.Coding.FormulaRecovery {ℓ} Ω♯r using ( keyOf-fst; module Decode )
```

<!--en-->
## The plan

A recursion over formula codes needs a domain that holds the keys of all formulas, at every arity. The arity cannot be fixed in advance, because the body of a quantifier is a formula of the next arity up. Fix a constructible set `A`{.Agda} as the alphabet of constants. The set we want contains the key of every formula over the members of `A`{.Agda}, and nothing else. We build it in two steps.

- The small-domain principle `smallDom`{.Agda} gives a constructible set that contains the key of every such formula. It contains many other sets as well.
- Separation then cuts the genuine keys out of it, by a formula `isCodeAny`{.Agda} in one free variable. The formula says that the first coordinate is an arity numeral, and that the entry lies in some set that is closed under the subformula keys and well shaped over `A`{.Agda}.

The decoding theorem for codes turns the second condition back into a formula, so the cut-out set has exactly the keys we want. The formulas are read in the constructible sets, with membership in the hierarchy written `_∈ᵗ_`{.Agda}.
<!--zh-->
## 方案

对公式码的递归需要一个定义域，它含有所有公式在每个元数下的键。元数不能事先固定，因为量词的主体是高一级元数的公式。固定可构造集合 `A`{.Agda} 作为常元的字母表。我们想要的集合含有 `A`{.Agda} 的成员为常元的每条公式的键，且不含别的东西。我们分两步构造它。

- 小定义域原理 `smallDom`{.Agda} 给出一个可构造集合，它含有每条这样的公式的键，也含有许多别的集合。
- 随后用分离从中切出真正的键，所用的是含一个自由变元的公式 `isCodeAny`{.Agda}。它说：第一坐标是元数数码，并且该条目属于某个对子公式的键封闭、在 `A`{.Agda} 上良构的集合。

码的解码定理把第二个条件转回公式，所以切出的集合恰含我们想要的键。公式在可构造集合上读出，[层级]{.term-ref #hierarchy}中的成员关系写作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 方針

符号についての再帰には、すべての論理式の鍵をすべてのアリティで含む定義域が要る。量化子の本体は一つ上のアリティの論理式なので、アリティを前もって固定することはできない。構成可能集合 `A`{.Agda} を定数のアルファベットとして固定する。求める集合は、`A`{.Agda} の要素を定数とするすべての論理式の鍵を含み、それ以外は含まない。これを二段階で作る。

- 小さな定義域の原理 `smallDom`{.Agda} は、そのようなすべての論理式の鍵を含む構成可能集合を与える。それは他の多くの集合も含む。
- 次に分出により、自由変数が一つの論理式 `isCodeAny`{.Agda} で本物の鍵を切り出す。この論理式は、第一座標がアリティの数項であり、その項目が部分式の鍵について閉じ `A`{.Agda} 上で整形式であるある集合に属することを述べる。

符号の復号定理が第二の条件を論理式に戻すので、切り出した集合はちょうど求める鍵をもつ。論理式は構成可能集合上で読まれ、階層での所属は `_∈ᵗ_`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The carrier `S`{.Agda} of the constructible universe and its membership `_∈ˢ_`{.Agda} are the vocabulary of the construction. The module `Connectives`{.Agda} supplies the logical operations on null propositions that the separating formula uses.
<!--zh-->
可构造宇宙的载体 `S`{.Agda} 及其成员关系 `_∈ˢ_`{.Agda} 是这一构造的词汇。模块 `Connectives`{.Agda} 提供分离公式所用的、零化命题上的逻辑运算。
<!--ja-->
構成可能宇宙の台 `S`{.Agda} とその所属 `_∈ˢ_`{.Agda} が、この構成の語彙である。モジュール `Connectives`{.Agda} は、分出の論理式が使う、零化命題上の論理演算を与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open Connectives {ℓ}
```

<!--en-->
The type `SetOf`{.Agda} of a predicate collects the constructible sets whose members are exactly the elements satisfying it, which is the shape of the result of separation. The satisfaction relation `_⊨_`{.Agda} for formulas over `S`{.Agda} is the shared one, imported from `L.Constructible`{.Agda}.
<!--zh-->
谓词的类型 `SetOf`{.Agda} 收集以满足该谓词的元素为全部成员的可构造集合，这正是分离结果的形状。`S`{.Agda} 上公式的满足关系 `_⊨_`{.Agda} 是共用的那个，从 `L.Constructible`{.Agda} 导入。
<!--ja-->
述語の型 `SetOf`{.Agda} は、その述語を満たす元をちょうど要素とする構成可能集合を集めたもので、分出の結果の形である。`S`{.Agda} 上の論理式の充足関係 `_⊨_`{.Agda} は共有のものであり、`L.Constructible`{.Agda} から取り込む。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf )
```

<!--en-->
## Keys at a stated arity and at some arity

A key is the numeral of its arity paired with a code, and the separating formula must recognize this shape. The first reader fixes the arity as a number. The formula `keyArityAtL c k`{.Agda} says that the entry at position `c`{.Agda} is a pair of the numeral `k`{.Agda} with something. It is the tag reader `tagAtL`{.Agda} under one existential quantifier, which supplies the second coordinate.

**Construction** (`keyArityAtL`{.Agda}) The formula binds the second coordinate `z`{.Agda} and applies `tagAtL`{.Agda} to the entry at `c`{.Agda}, shifted by one, and to `z`{.Agda} at position zero.
<!--zh-->
## 给定元数的键与某个元数的键

键是它的元数的数码与一个码配成的对，分离公式必须识别这个形状。第一个读式把元数固定为一个数。公式 `keyArityAtL c k`{.Agda} 说，位置 `c`{.Agda} 处的条目是数码 `k`{.Agda} 与某物的对。它是标签读式 `tagAtL`{.Agda} 加上一个存在量词，由后者提供第二坐标。

**构造** (`keyArityAtL`{.Agda}) 这条公式约束第二坐标 `z`{.Agda}，并把 `tagAtL`{.Agda} 作用于移动一位后的 `c`{.Agda} 处条目和零号位置的 `z`{.Agda}。
<!--ja-->
## 指定されたアリティの鍵と、あるアリティの鍵

鍵はアリティの数項と符号の対であり、分出の論理式はこの形を認識しなければならない。最初の読み取り式はアリティを一つの数に固定する。論理式 `keyArityAtL c k`{.Agda} は、位置 `c`{.Agda} の項目が数項 `k`{.Agda} と何かの対であることを述べる。これは、タグの読み取り式 `tagAtL`{.Agda} に存在量化子を一つ付けたもので、存在量化子が第二座標を与える。

**構成** (`keyArityAtL`{.Agda}) この論理式は第二座標 `z`{.Agda} を束縛し、一つずらした `c`{.Agda} の項目と位置 0 の `z`{.Agda} に `tagAtL`{.Agda} を適用する。
<!--/-->

```agda
keyArityAtL : ∀ {n} → Fin n → ℕ → Formula S n
keyArityAtL c k = ∃̇ (tagAtL (suc c) k zero)
```

<!--en-->
**Lemma** (`keyArityAtL-out`{.Agda}) If the entry at `c`{.Agda} satisfies `keyArityAtL c k`{.Agda}, then it is a pair of `# k`{.Agda} with some `z`{.Agda}. The conclusion is a sheaf existential, since the formula supplies its witness in that weak sense.
<!--zh-->
**引理** (`keyArityAtL-out`{.Agda}) 若 `c`{.Agda} 处的条目满足 `keyArityAtL c k`{.Agda}，则它是 `# k`{.Agda} 与某个 `z`{.Agda} 的对。结论是层化存在量化，因为公式在这种较弱的意义上提供见证。
<!--ja-->
**補題** (`keyArityAtL-out`{.Agda}) `c`{.Agda} の項目が `keyArityAtL c k`{.Agda} を満たすなら、それは `# k`{.Agda} とある `z`{.Agda} の対である。論理式が証人をこの弱い意味で与えるので、結論は層化存在量化である。
<!--/-->

```agda
keyArityAtL-out : ∀ {n} (c : Fin n) (k : ℕ) (γ : Vec S n)
                → ⟨ γ ⊨ keyArityAtL c k ⟩♯
                → ∥ (Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# k) (z .fst))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis is a sheaf existential, so `map♯`{.Agda} acts on its witness. The adequacy theorem `tagAtL-adequate`{.Agda}, transported along the satisfaction, turns the pair atom into the required equation.
<!--zh-->
**证明** 假设是层化存在量化，所以 `map♯`{.Agda} 作用于它的见证。充分性定理 `tagAtL-adequate`{.Agda} 沿满足关系搬运，把对原子变成所需的等式。
<!--ja-->
**証明** 仮定は層化存在量化なので、`map♯`{.Agda} がその証人に作用する。妥当性定理 `tagAtL-adequate`{.Agda} を充足に沿って輸送すると、対原子が求める等式になる。
<!--/-->

```agda
keyArityAtL-out c k γ = map♯
  (λ { (z , hz) →
    z , subst ⟨_⟩♯ (tagAtL-adequate (suc c) k zero (z ∷ γ)) hz })
```

<!--en-->
**Lemma** (`keyArityAtL-in`{.Agda}) Conversely, if the entry at `c`{.Agda} is the pair of `# k`{.Agda} with `z`{.Agda}, then it satisfies `keyArityAtL c k`{.Agda}.
<!--zh-->
**引理** (`keyArityAtL-in`{.Agda}) 反过来，若 `c`{.Agda} 处的条目是 `# k`{.Agda} 与 `z`{.Agda} 的对，则它满足 `keyArityAtL c k`{.Agda}。
<!--ja-->
**補題** (`keyArityAtL-in`{.Agda}) 逆に、`c`{.Agda} の項目が `# k`{.Agda} と `z`{.Agda} の対なら、それは `keyArityAtL c k`{.Agda} を満たす。
<!--/-->

```agda
keyArityAtL-in : ∀ {n} (c : Fin n) (k : ℕ) (γ : Vec S n) (z : S)
               → (lookup c γ) .fst ≡ pr (# k) (z .fst)
               → ⟨ γ ⊨ keyArityAtL c k ⟩♯
```

<!--en-->
**Proof** The given `z`{.Agda} is the witness, packaged by `∣_∣♯`{.Agda}, and the equation is transported backwards along `tagAtL-adequate`{.Agda}.
<!--zh-->
**证明** 给定的 `z`{.Agda} 就是见证，用 `∣_∣♯`{.Agda} 包装，等式沿 `tagAtL-adequate`{.Agda} 反向搬运。
<!--ja-->
**証明** 与えられた `z`{.Agda} が証人であり、`∣_∣♯`{.Agda} で包み、等式を `tagAtL-adequate`{.Agda} に沿って逆向きに輸送する。
<!--/-->

```agda
keyArityAtL-in c k γ z e =
  ∣ z , subst ⟨_⟩♯ (sym (tagAtL-adequate (suc c) k zero (z ∷ γ))) e ∣♯
```

<!--en-->
The reader above names the arity as a number outside the formula. A set that must hold keys of every arity cannot do that, so the arity has to become a bound set, and the formula has to say of this set what `# k`{.Agda} gives directly: that it is a numeral. The constructible set `ωʟ`{.Agda} has as members exactly the numerals, so "the arity lies in `ωʟ`{.Agda}" is the condition.

**Construction** (`arityNumAtL`{.Agda}) The formula `arityNumAtL c`{.Agda} binds two sets, an arity and a second coordinate. It says that the entry at `c`{.Agda} is their pair, by `prAtL`{.Agda}, and that the arity belongs to `ωʟ`{.Agda}.
<!--zh-->
上面的读式在公式之外把元数写成一个数。必须容纳每个元数的键的集合不能这样做，所以元数必须变成被约束的集合，公式必须对这个集合说出 `# k`{.Agda} 直接给出的内容：它是数码。可构造集合 `ωʟ`{.Agda} 恰以数码为成员，所以「元数属于 `ωʟ`{.Agda}」就是这个条件。

**构造** (`arityNumAtL`{.Agda}) 公式 `arityNumAtL c`{.Agda} 约束两个集合，一个元数和一个第二坐标。它说 `c`{.Agda} 处的条目是它们的对，这由 `prAtL`{.Agda} 表达，并且该元数属于 `ωʟ`{.Agda}。
<!--ja-->
上の読み取り式は、アリティを論理式の外の数として名指す。あらゆるアリティの鍵を保持する集合にはそれができないので、アリティは束縛された集合になり、論理式はこの集合について、`# k`{.Agda} が直接与えること、すなわちそれが数項であることを述べなければならない。構成可能集合 `ωʟ`{.Agda} はちょうど数項を要素とするので、「アリティが `ωʟ`{.Agda} に属する」がその条件である。

**構成** (`arityNumAtL`{.Agda}) 論理式 `arityNumAtL c`{.Agda} は二つの集合、アリティと第二座標を束縛する。`c`{.Agda} の項目がそれらの対であること (`prAtL`{.Agda} で表す) と、アリティが `ωʟ`{.Agda} に属することを述べる。
<!--/-->

```agda
arityNumAtL : ∀ {n} → Fin n → Formula S n
arityNumAtL c = ∃̇ (∃̇ (prAtL (suc (suc c)) (suc zero) zero
                     ∧̇ (var (suc zero) ∈̇ con ωʟ)))
```

<!--en-->
**Lemma** (`arityNumAtL-out`{.Agda}) If the entry at `c`{.Agda} satisfies `arityNumAtL c`{.Agda}, then there merely exist a number `m`{.Agda} and a set `z`{.Agda} such that the entry is the pair of `# m`{.Agda} with `z`{.Agda}. This is the form that the decoding theorem takes as its arity argument.
<!--zh-->
**引理** (`arityNumAtL-out`{.Agda}) 若 `c`{.Agda} 处的条目满足 `arityNumAtL c`{.Agda}，则存在数 `m`{.Agda} 与集合 `z`{.Agda}，使该条目是 `# m`{.Agda} 与 `z`{.Agda} 的对，这里的存在是层化存在量化。解码定理正是以这种形式接收它的元数参数。
<!--ja-->
**補題** (`arityNumAtL-out`{.Agda}) `c`{.Agda} の項目が `arityNumAtL c`{.Agda} を満たすなら、その項目が `# m`{.Agda} と `z`{.Agda} の対であるような数 `m`{.Agda} と集合 `z`{.Agda} が、層化存在量化の意味で存在する。復号定理がアリティの引数として受け取るのはこの形である。
<!--/-->

```agda
arityNumAtL-out : ∀ {n} (c : Fin n) (γ : Vec S n)
                → ⟨ γ ⊨ arityNumAtL c ⟩♯
                → ∥ (Σ[ m ∶ ℕ ] Σ[ z ∶ S ]
                      ((lookup c γ) .fst ≡ pr (# m) (z .fst))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The two existential quantifiers of the formula are two sheaf existentials. We open them one after the other with `bind♯`{.Agda}, which is available because the target is again a sheaf existential, and hand the arity and the second coordinate to a local function `go`{.Agda}.
<!--zh-->
**证明** 公式的两个存在量词是两个层化存在量化。我们用 `bind♯`{.Agda} 依次打开它们，因为目标仍是层化存在量化，所以可以这样做，然后把元数与第二坐标交给局部函数 `go`{.Agda}。
<!--ja-->
**証明** 論理式の二つの存在量化子は二つの層化存在量化である。目標がやはり層化存在量化なので使える `bind♯`{.Agda} で、それらを順に開き、アリティと第二座標を局所関数 `go`{.Agda} に渡す。
<!--/-->

```agda
arityNumAtL-out c γ h = bind♯ h (λ w₁ → bind♯ (w₁ .snd) (λ w₂ →
  go (w₁ .fst) (w₂ .fst) (w₂ .snd .fst) (w₂ .snd .snd)))
  where
```

<!--en-->
The function `go`{.Agda} receives the pair atom and the membership of the arity in `ωʟ`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 接收对原子的满足关系和元数属于 `ωʟ`{.Agda} 的证明。
<!--ja-->
関数 `go`{.Agda} は、対原子の充足と、アリティが `ωʟ`{.Agda} に属することの証明を受け取る。
<!--/-->

```agda
  go : (ar z : S)
     → ⟨ (z ∷ ar ∷ γ) ⊨ prAtL (suc (suc c)) (suc zero) zero ⟩♯
     → ⟨ ar ∈ˢ ωʟ ⟩♯
     → ∥ (Σ[ m ∶ ℕ ] Σ[ z' ∶ S ]
           ((lookup c γ) .fst ≡ pr (# m) (z' .fst))) ∥♯[ ℓ ]
```

<!--en-->
Membership in `ωʟ`{.Agda} is itself a sheaf existential: by `ω-specL`{.Agda}, it is the statement that the arity is merely the numeral of some number. The function `map♯`{.Agda} acts on that number `m`{.Agda}, which together with `z`{.Agda} is the witness.
<!--zh-->
属于 `ωʟ`{.Agda} 本身就是层化存在量化：由 `ω-specL`{.Agda}，它说明元数仅仅是某个数的数码。函数 `map♯`{.Agda} 作用于这个数 `m`{.Agda}，它与 `z`{.Agda} 一起构成见证。
<!--ja-->
`ωʟ`{.Agda} への所属はそれ自体が層化存在量化である。`ω-specL`{.Agda} により、それはアリティがある数の数項であるという主張である。関数 `map♯`{.Agda} はその数 `m`{.Agda} に作用し、それが `z`{.Agda} とともに証人となる。
<!--/-->

```agda
  go ar z hp hω = map♯
    (λ { (m , qm) → lower m , z
```

<!--en-->
The pair atom gives an equation of the entry with the pair of the arity and `z`{.Agda}, and the equation of the arity with the numeral of `m`{.Agda}, composed with `numeralL-fst`{.Agda}, rewrites it to the pair of `# m`{.Agda} and `z`{.Agda}.
<!--zh-->
对原子给出该条目等于元数与 `z`{.Agda} 的对的等式；元数等于 `m`{.Agda} 的数码的等式，与 `numeralL-fst`{.Agda} 复合后，把它改写为 `# m`{.Agda} 与 `z`{.Agda} 的对。
<!--ja-->
対原子は項目がアリティと `z`{.Agda} の対に等しいという等式を与え、アリティが `m`{.Agda} の数項に等しいという等式を `numeralL-fst`{.Agda} と合成すると、それが `# m`{.Agda} と `z`{.Agda} の対に書き換わる。
<!--/-->

```agda
       , ( subst ⟨_⟩♯
             (prAtL-adequate (suc (suc c)) (suc zero) zero (z ∷ ar ∷ γ)) hp
         ∙ cong (λ w → pr w (z .fst)) (qm ∙ numeralL-fst (lower m)) ) })
    (subst ⟨_⟩♯ (ω-specL ar) hω)
```

<!--en-->
**Lemma** (`arityNumAtL-in`{.Agda}) Conversely, if the entry at `c`{.Agda} is the pair of `# m`{.Agda} with `z`{.Agda}, then it satisfies `arityNumAtL c`{.Agda}.
<!--zh-->
**引理** (`arityNumAtL-in`{.Agda}) 反过来，若 `c`{.Agda} 处的条目是 `# m`{.Agda} 与 `z`{.Agda} 的对，则它满足 `arityNumAtL c`{.Agda}。
<!--ja-->
**補題** (`arityNumAtL-in`{.Agda}) 逆に、`c`{.Agda} の項目が `# m`{.Agda} と `z`{.Agda} の対なら、それは `arityNumAtL c`{.Agda} を満たす。
<!--/-->

```agda
arityNumAtL-in : ∀ {n} (c : Fin n) (γ : Vec S n) (m : ℕ) (z : S)
               → (lookup c γ) .fst ≡ pr (# m) (z .fst)
               → ⟨ γ ⊨ arityNumAtL c ⟩♯
```

<!--en-->
**Proof** The witnesses are the constructible numeral `numeralL m`{.Agda} and `z`{.Agda}. The pair atom follows from the equation by `prAtL-adequate`{.Agda} and `numeralL-fst`{.Agda}, read backwards. The membership of the numeral in `ωʟ`{.Agda} follows from `ω-specL`{.Agda} with the number `m`{.Agda} as witness.
<!--zh-->
**证明** 见证是可构造数码 `numeralL m`{.Agda} 与 `z`{.Agda}。对原子由等式经 `prAtL-adequate`{.Agda} 与 `numeralL-fst`{.Agda} 反向读出。该数码属于 `ωʟ`{.Agda}，则由 `ω-specL`{.Agda} 以数 `m`{.Agda} 作见证得到。
<!--ja-->
**証明** 証人は構成可能な数項 `numeralL m`{.Agda} と `z`{.Agda} である。対原子は、等式から `prAtL-adequate`{.Agda} と `numeralL-fst`{.Agda} を逆向きに読んで得られる。この数項が `ωʟ`{.Agda} に属することは、数 `m`{.Agda} を証人とする `ω-specL`{.Agda} から従う。
<!--/-->

```agda
arityNumAtL-in c γ m z e = ∣ numeralL m , ∣ z
  , ( subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc c)) (suc zero) zero
        (z ∷ numeralL m ∷ γ)))
        (e ∙ cong (λ w → pr w (z .fst)) (sym (numeralL-fst m)))
    , subst ⟨_⟩♯ (sym (ω-specL (numeralL m))) ∣ lift m , refl ∣♯ ) ∣♯ ∣♯
```

<!--en-->
## The predicate

The arity condition says nothing about whether the second coordinate is a genuine code. That is the job of the second conjunct: the entry must lie in a set that is closed under the subformula keys and well shaped over the alphabet. Such a set is a witness that the decoding theorem can consume.

**Construction** (`hasWitnessAt`{.Agda}) The formula `hasWitnessAt A x`{.Agda} binds a set and says that the entry at position `x`{.Agda} belongs to it, that it satisfies `closedAt`{.Agda}, and that it satisfies `shapedAt`{.Agda} over the alphabet at position `A`{.Agda}. Nothing here is bounded, and nothing has to be: the witness comes from the subformula closure of a formula in one direction, and is consumed as a constructible set in the other.
<!--zh-->
## 谓词

元数条件并不说明第二坐标是否是真正的码，这是第二个合取项的工作：该条目必须属于一个对子公式的键封闭、并在字母表上良构的集合。这样的集合是解码定理可以使用的见证。

**构造** (`hasWitnessAt`{.Agda}) 公式 `hasWitnessAt A x`{.Agda} 约束一个集合，并说位置 `x`{.Agda} 处的条目属于它，它满足 `closedAt`{.Agda}，并且在位置 `A`{.Agda} 处的字母表上满足 `shapedAt`{.Agda}。这里没有任何东西是有界的，也不必有界：见证在一个方向上来自公式的子公式闭包，在另一个方向上被当作可构造集合使用。
<!--ja-->
## 述語

アリティの条件は、第二座標が本物の符号かどうかについては何も述べない。それは第二の連言項の役目であり、項目は、部分式の鍵について閉じ、アルファベット上で整形式である集合に属さなければならない。このような集合が、復号定理の使える証人である。

**構成** (`hasWitnessAt`{.Agda}) 論理式 `hasWitnessAt A x`{.Agda} は集合を束縛し、位置 `x`{.Agda} の項目がそれに属すること、それが `closedAt`{.Agda} を満たすこと、位置 `A`{.Agda} のアルファベット上で `shapedAt`{.Agda} を満たすことを述べる。ここには有界なものは何もなく、その必要もない。証人は、一方の向きでは論理式の部分式の閉包から来て、他方の向きでは構成可能集合として消費される。
<!--/-->

```agda
hasWitnessAt : ∀ {n} → Fin n → Fin n → Formula S n
hasWitnessAt A x = ∃̇ ((var (suc x) ∈̇ var zero)
                      ∧̇ (closedAt zero ∧̇ shapedAt zero (suc A)))
```

<!--en-->
**Construction** (`hasWitness`{.Agda}) For separation, the alphabet must be a constant. The formula `hasWitness A`{.Agda} binds a set equal to the constant `A`{.Agda}, and applies `hasWitnessAt`{.Agda} with that set as the alphabet. It has one free variable, the entry.
<!--zh-->
**构造** (`hasWitness`{.Agda}) 为了作分离，字母表必须是常元。公式 `hasWitness A`{.Agda} 约束一个等于常元 `A`{.Agda} 的集合，并以该集合为字母表应用 `hasWitnessAt`{.Agda}。它有一个自由变元，即该条目。
<!--ja-->
**構成** (`hasWitness`{.Agda}) 分出のために、アルファベットは定数でなければならない。論理式 `hasWitness A`{.Agda} は定数 `A`{.Agda} に等しい集合を束縛し、その集合をアルファベットとして `hasWitnessAt`{.Agda} を適用する。自由変数は項目の一つだけである。
<!--/-->

```agda
hasWitness : S → Formula S 1
hasWitness A = ∃̇ ((var zero ≐ con A) ∧̇ hasWitnessAt zero (suc zero))
```

<!--en-->
**Construction** (`isCodeAny`{.Agda}) The predicate that separation will use is the conjunction of the arity condition and the witness condition at the single free variable.
<!--zh-->
**构造** (`isCodeAny`{.Agda}) 分离将要使用的谓词，是在唯一的自由变元处，元数条件与见证条件的合取。
<!--ja-->
**構成** (`isCodeAny`{.Agda}) 分出が使う述語は、唯一の自由変数での、アリティの条件と証人の条件の連言である。
<!--/-->

```agda
isCodeAny : S → Formula S 1
isCodeAny A = arityNumAtL zero ∧̇ hasWitness A
```

<!--en-->
## The superset and the set

The alphabet is a fixed constructible set `A`{.Agda}, and the constants of a formula are the members of `A`{.Agda}, presented by the index type `⟪ A .fst ⟫`{.Agda}. The module below works with this one set. It first embeds the presented members into the hierarchy, which makes a formula over the index type into a formula whose constants are sets, and gives the codes and keys of such formulas as constructible sets. It then builds the superset, separates the keys, and proves the two membership directions for the result.
<!--zh-->
## 超集与集合

字母表是固定的可构造集合 `A`{.Agda}，公式的常元就是 `A`{.Agda} 的成员，由下标类型 `⟪ A .fst ⟫`{.Agda} 呈现。下面的模块处理这一个集合。它先把被呈现的成员嵌入[层级]{.term-ref #hierarchy}，使以下标类型为常元的公式变成以集合为常元的公式，并把这些公式的码与键作为可构造集合给出。随后它构造超集，分离出键，并对结果证明成员关系的两个方向。
<!--ja-->
## 上位集合と集合

アルファベットは固定された構成可能集合 `A`{.Agda} であり、論理式の定数は `A`{.Agda} の要素で、添字型 `⟪ A .fst ⟫`{.Agda} で表される。以下のモジュールはこの一つの集合を扱う。まず表された要素を階層へ埋め込み、添字型上の論理式を、定数が集合である論理式にし、そのような論理式の符号と鍵を構成可能集合として与える。次に上位集合を作り、鍵を分出し、結果について所属の二つの向きを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The embedding `ι`{.Agda} sends an index `m`{.Agda} to the member of `A`{.Agda} that it presents. Each such member lies in `A`{.Agda}, by the presentation, and is constructible because `L`{.Agda} is transitive; the second fact is `ιL`{.Agda}.
<!--zh-->
嵌入 `ι`{.Agda} 把下标 `m`{.Agda} 送到它所呈现的 `A`{.Agda} 的成员。每个这样的成员由呈现属于 `A`{.Agda}，又因为可构造宇宙是传递的而是可构造的；第二个事实是 `ιL`{.Agda}。
<!--ja-->
埋め込み `ι`{.Agda} は添字 `m`{.Agda} を、それが表す `A`{.Agda} の要素へ送る。そのような要素は表示により `A`{.Agda} に属し、構成可能宇宙が推移的であるため構成可能である。第二の事実が `ιL`{.Agda} である。
<!--/-->

```agda
  private
    ι : ⟪ A .fst ⟫ → V♯
    ι = ⟪ A .fst ⟫↪
```

<!--en-->
The membership `ι∈`{.Agda} comes from the presentation of `A`{.Agda} by its own members.
<!--zh-->
成员关系 `ι∈`{.Agda} 来自 `A`{.Agda} 由其自身成员给出的呈现。
<!--ja-->
所属 `ι∈`{.Agda} は、`A`{.Agda} をその要素自身で表すことから従う。
<!--/-->

```agda
    ι∈ : (m : ⟪ A .fst ⟫) → ι m ∈ᵗ A .fst
    ι∈ m = member (A .fst) m
```

<!--en-->
Transitivity of `L`{.Agda} (`isL-trans`{.Agda}) turns a member of the constructible set `A`{.Agda} into a constructible set.
<!--zh-->
可构造宇宙的传递性 (`isL-trans`{.Agda}) 把可构造集合 `A`{.Agda} 的成员变成可构造集合。
<!--ja-->
構成可能宇宙の推移性 (`isL-trans`{.Agda}) が、構成可能集合 `A`{.Agda} の要素を構成可能集合にする。
<!--/-->

```agda
    ιL : (m : ⟪ A .fst ⟫) → ⟨ isL (ι m) ⟩
    ιL m = isL-trans {x = A .fst} {y = ι m} (ι∈ m) (A .snd)
```

<!--en-->
**Construction** (`codeS`{.Agda}) The code of a formula over the index type is the code of the formula obtained by replacing each constant `m`{.Agda} by `ι m`{.Agda}. It is constructible by `codeL`{.Agda}.
<!--zh-->
**构造** (`codeS`{.Agda}) 以下标类型为常元的公式的码，是把每个常元 `m`{.Agda} 换成 `ι m`{.Agda} 后所得公式的码。它由 `codeL`{.Agda} 是可构造的。
<!--ja-->
**構成** (`codeS`{.Agda}) 添字型上の論理式の符号は、各定数 `m`{.Agda} を `ι m`{.Agda} に置き換えて得られる論理式の符号である。それは `codeL`{.Agda} により構成可能である。
<!--/-->

```agda
  codeS : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
  codeS φ = VCode.⌜ mapFo ι φ ⌝ , codeL ι ιL φ
```

<!--en-->
**Construction** (`keyS`{.Agda}) The key of a formula pairs the numeral of its arity with its code. It is constructible by `keyL`{.Agda}.
<!--zh-->
**构造** (`keyS`{.Agda}) 公式的键把它的元数的数码与它的码配成对。它由 `keyL`{.Agda} 是可构造的。
<!--ja-->
**構成** (`keyS`{.Agda}) 論理式の鍵は、そのアリティの数項と符号の対である。それは `keyL`{.Agda} により構成可能である。
<!--/-->

```agda
  keyS : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
  keyS φ = key ι ιL φ , keyL ι ιL φ

  private
```

<!--en-->
**Construction** (`smallAny`{.Agda}) The index of all formulas of all arities, `Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n`{.Agda}, is a type at the level `ℓ`{.Agda}. The principle `smallDom`{.Agda} therefore applies to the family that sends a pair of an arity and a formula to its key. It returns a constructible set that contains every key. It contains many other sets too, and separation will remove them.
<!--zh-->
**构造** (`smallAny`{.Agda}) 所有元数下所有公式的下标 `Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n`{.Agda} 是等级 `ℓ`{.Agda} 的类型。因此原理 `smallDom`{.Agda} 适用于把元数与公式的对送到它的键的族。它返回一个含有每个键的可构造集合。它也含有许多别的集合，随后由分离去掉。
<!--ja-->
**構成** (`smallAny`{.Agda}) すべてのアリティのすべての論理式の添字 `Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n`{.Agda} は、レベル `ℓ`{.Agda} の型である。したがって原理 `smallDom`{.Agda} が、アリティと論理式の対をその鍵へ送る族に適用できる。それはすべての鍵を含む構成可能集合を返す。他の多くの集合も含むが、それらは分出が取り除く。
<!--/-->

```agda
    smallAny : Σ[ d ∶ S ] ((p : Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n)
                          → ⟨ keyS (p .snd) ∈ˢ d ⟩♯)
    smallAny = smallDom (Σ[ n ∶ ℕ ] Formula ⟪ A .fst ⟫ n) (λ p → keyS (p .snd))
```

<!--en-->
**Construction** (`sepAny`{.Agda}) Separation by `isCodeAny`{.Agda} gives a unique constructible set whose members are the elements of `smallAny`{.Agda} that satisfy the predicate. The general-formula separation `hasSeparationL`{.Agda} applies, because `isCodeAny`{.Agda} has unbounded quantifiers.
<!--zh-->
**构造** (`sepAny`{.Agda}) 用 `isCodeAny`{.Agda} 作分离，得到唯一的可构造集合，其成员是 `smallAny`{.Agda} 中满足该谓词的元素。适用的是对一般公式的分离 `hasSeparationL`{.Agda}，因为 `isCodeAny`{.Agda} 含有无界量词。
<!--ja-->
**構成** (`sepAny`{.Agda}) `isCodeAny`{.Agda} による分出は、`smallAny`{.Agda} の元のうちその述語を満たすものをちょうど要素とする、一意な構成可能集合を与える。`isCodeAny`{.Agda} は非有界量化子をもつので、一般の論理式の分出 `hasSeparationL`{.Agda} が適用される。
<!--/-->

```agda
    sepAny : isContr
      (SetOf (λ x → (x ∈ˢ smallAny .fst) ∧̃ ((x ∷ []) ⊨ isCodeAny A)))
    sepAny = hasSeparationL (smallAny .fst) (isCodeAny A)
```

<!--en-->
## The witness, in and out

The second conjunct is proved once, at a variable arity, a variable alphabet position and a variable environment, and everything below applies it. The arity may be variable because the conjunct never mentions it, and the alphabet and the environment may be variable because the lemmas it is built from already take them so.

**Lemma** (`witnessAt-in`{.Agda}) If the entry at `b`{.Agda} is the alphabet `A`{.Agda} and the entry at `c`{.Agda} is the key of a formula `φ`{.Agda}, then `hasWitnessAt b c`{.Agda} holds.
<!--zh-->
## 见证的进与出

第二个合取项一次证明，其中元数、字母表位置与环境都是变量，下面的一切都应用它。元数可以是变量，因为这个合取项从不提及它；字母表与环境可以是变量，因为构成它的引理本来就是这样取它们的。

**引理** (`witnessAt-in`{.Agda}) 若 `b`{.Agda} 处的条目是字母表 `A`{.Agda}，`c`{.Agda} 处的条目是公式 `φ`{.Agda} 的键，则 `hasWitnessAt b c`{.Agda} 成立。
<!--ja-->
## 証人を入れる、取り出す

第二の連言項は、アリティ、アルファベットの位置、環境のすべてを変数にして一度だけ証明し、以下のすべてがそれを適用する。アリティを変数にできるのは、この連言項がそれに言及しないからであり、アルファベットと環境を変数にできるのは、それを構成する補題がすでにそれらをそのように取るからである。

**補題** (`witnessAt-in`{.Agda}) `b`{.Agda} の項目がアルファベット `A`{.Agda} であり、`c`{.Agda} の項目が論理式 `φ`{.Agda} の鍵なら、`hasWitnessAt b c`{.Agda} が成り立つ。
<!--/-->

```agda
  witnessAt-in : ∀ {n k} (b c : Fin n) (γ : Vec S n) (φ : Formula ⟪ A .fst ⟫ k)
               → (lookup b γ) .fst ≡ A .fst
               → (lookup c γ) .fst ≡ (keyS φ) .fst
               → ⟨ γ ⊨ hasWitnessAt b c ⟩♯
```

<!--en-->
**Proof** The witness is the subformula closure `clo ι ιL φ`{.Agda} of `φ`{.Agda}. It supplies the three things that the formula asks for. The key lies in it by `key∈closure`{.Agda}, moved along the equation `qc`{.Agda}. It is closed by `closureClosed`{.Agda}. It is well shaped by `closureShaped`{.Agda}, which asks one thing more: that every constant lies in the alphabet. The equation `qb`{.Agda} carries this fact from `A`{.Agda} to the entry at `b`{.Agda}.
<!--zh-->
**证明** 见证是 `φ`{.Agda} 的子公式闭包 `clo ι ιL φ`{.Agda}。它提供公式所要求的三件事。键属于它，这由 `key∈closure`{.Agda} 沿等式 `qc`{.Agda} 搬运得到。它是封闭的，由 `closureClosed`{.Agda}。它是良构的，由 `closureShaped`{.Agda}，后者多要求一件事：每个常元都属于字母表。等式 `qb`{.Agda} 把这个事实从 `A`{.Agda} 搬到 `b`{.Agda} 处的条目。
<!--ja-->
**証明** 証人は `φ`{.Agda} の部分式の閉包 `clo ι ιL φ`{.Agda} である。それは論理式が求める三つのものを与える。鍵がそれに属することは `key∈closure`{.Agda} を等式 `qc`{.Agda} に沿って移して得る。閉じていることは `closureClosed`{.Agda} による。整形式であることは `closureShaped`{.Agda} による。これはさらに、すべての定数がアルファベットに属することを求める。等式 `qb`{.Agda} がこの事実を `A`{.Agda} から `b`{.Agda} の項目へ移す。
<!--/-->

```agda
  witnessAt-in b c γ φ qb qc = ∣ clo ι ιL φ
    , ( subst (λ w → w ∈ᵗ (clo ι ιL φ) .fst) (sym qc) (key∈closure ι ιL φ)
      , ( closureClosed ι ιL φ γ
        , closureShaped ι ιL φ b γ
            (λ m → subst (λ w → ι m ∈ᵗ w) (sym qb) (ι∈ m)) ) ) ∣♯
```

<!--en-->
**Lemma** (`witnessAt-out`{.Agda}) Conversely, suppose that the entry at `b`{.Agda} is `A`{.Agda}, that `hasWitnessAt b c`{.Agda} holds, and that the entry at `c`{.Agda} is already known to be a pair of the numeral `# k`{.Agda} with something. Then the entry is merely the key of a formula over `A`{.Agda} at arity `k`{.Agda}. The arity is supplied from outside because the decoding theorem takes it as an argument, and the second conjunct of `isCodeAny`{.Agda} would not supply it.
<!--zh-->
**引理** (`witnessAt-out`{.Agda}) 反过来，设 `b`{.Agda} 处的条目是 `A`{.Agda}，`hasWitnessAt b c`{.Agda} 成立，并且已知 `c`{.Agda} 处的条目是数码 `# k`{.Agda} 与某物的对。那么该条目仅仅是元数 `k`{.Agda} 下一条以 `A`{.Agda} 为字母表的公式的键，这里的「仅仅」指层化存在量化。元数由外部提供，因为解码定理把它当作参数，而 `isCodeAny`{.Agda} 的第二个合取项不会提供它。
<!--ja-->
**補題** (`witnessAt-out`{.Agda}) 逆に、`b`{.Agda} の項目が `A`{.Agda} であり、`hasWitnessAt b c`{.Agda} が成り立ち、`c`{.Agda} の項目が数項 `# k`{.Agda} と何かの対であることがすでに分かっているとする。このとき、その項目は、アリティ `k`{.Agda} での `A`{.Agda} 上の論理式の鍵であり、これは層化存在量化の意味で成り立つ。アリティは外から与える。復号定理がそれを引数として取り、`isCodeAny`{.Agda} の第二の連言項はそれを与えないからである。
<!--/-->

```agda
  witnessAt-out : ∀ {n} (b c : Fin n) (γ : Vec S n)
                → (lookup b γ) .fst ≡ A .fst
                → ⟨ γ ⊨ hasWitnessAt b c ⟩♯
```

<!--en-->
The last hypothesis supplies the arity `k`{.Agda} from outside, as the shape of the entry at `c`{.Agda}. The conclusion is then a sheaf existential of a formula with `k`{.Agda} free variables whose key is that entry.
<!--zh-->
最后一个假设从外部提供元数 `k`{.Agda}，即 `c`{.Agda} 处条目的形状。于是结论是一个层化存在量化：存在一个带 `k`{.Agda} 个自由变元的公式，它的键就是该条目。
<!--ja-->
最後の仮定は、位置 `c`{.Agda} の項目の形として、アリティ `k`{.Agda} を外から与える。すると結論は、自由変数を `k`{.Agda} 個もちその鍵がその項目である論理式についての層化存在量化になる。
<!--/-->

```agda
                → (k : ℕ) (z : S) → (lookup c γ) .fst ≡ pr (# k) (z .fst)
                → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ]
                      ((lookup c γ) .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis `hw`{.Agda} is a sheaf existential of a witness set, and `bind♯`{.Agda} opens it, since the target is again a sheaf existential. The local function `viaSlot`{.Agda} receives the set together with the three facts about it.
<!--zh-->
**证明** 假设 `hw`{.Agda} 是关于见证集合的层化存在量化，`bind♯`{.Agda} 把它打开，因为目标仍是层化存在量化。局部函数 `viaSlot`{.Agda} 接收这个集合以及关于它的三个事实。
<!--ja-->
**証明** 仮定 `hw`{.Agda} は証人の集合についての層化存在量化であり、目標がやはり層化存在量化なので、`bind♯`{.Agda} がそれを開く。局所関数 `viaSlot`{.Agda} は、その集合とそれに関する三つの事実を受け取る。
<!--/-->

```agda
  witnessAt-out b c γ qb hw k z qz = bind♯ hw viaSlot
    where
```

<!--en-->
The type `Target`{.Agda} names the conclusion: a sheaf existential of a formula `ψ`{.Agda} at arity `k`{.Agda} whose key is the entry at `c`{.Agda}.
<!--zh-->
类型 `Target`{.Agda} 为结论命名：关于元数 `k`{.Agda} 下的公式 `ψ`{.Agda} 的层化存在量化，其键是 `c`{.Agda} 处的条目。
<!--ja-->
型 `Target`{.Agda} は結論に名前を与える。アリティ `k`{.Agda} での論理式 `ψ`{.Agda} で、その鍵が `c`{.Agda} の項目であるものについての層化存在量化である。
<!--/-->

```agda
    Target : Type (ℓ-suc ℓ)
    Target = ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ]
                 ((lookup c γ) .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
The decoding theorem needs the alphabet to be covered by the embedding: every member of the set at `b`{.Agda} is the image of an index. Since the entry at `b`{.Agda} is `A`{.Agda}, this is the presentation of `A`{.Agda} by its own members, through `∈-asFiber`{.Agda}.
<!--zh-->
解码定理要求字母表被嵌入所覆盖：`b`{.Agda} 处集合的每个成员都是某个下标的像。因为 `b`{.Agda} 处的条目是 `A`{.Agda}，这就是 `A`{.Agda} 由其自身成员给出的呈现，经 `∈-asFiber`{.Agda} 得到。
<!--ja-->
復号定理は、アルファベットが埋め込みで覆われることを要求する。`b`{.Agda} の集合のすべての要素は、ある添字の像である。`b`{.Agda} の項目は `A`{.Agda} なので、これは `A`{.Agda} をその要素自身で表すことであり、`∈-asFiber`{.Agda} を通して得られる。
<!--/-->

```agda
    onto : (y : V♯) → y ∈ᵗ (lookup b γ) .fst
         → ∥ Σ[ m ∶ ⟪ A .fst ⟫ ] (ι m ≡ y) ∥♯[ ℓ ]
    onto y y∈ = ∣ ∈-asFiber (subst (λ w → y ∈ᵗ w) qb y∈) ∣♯
```

<!--en-->
The type of `viaSlot`{.Agda} states the case: a set `C`{.Agda} that contains the entry at `c`{.Agda}, is closed, and is well shaped over the alphabet at `b`{.Agda}, yields the conclusion `Target`{.Agda}.
<!--zh-->
`viaSlot`{.Agda} 的类型陈述这一情形：集合 `C`{.Agda} 含有 `c`{.Agda} 处的条目，是封闭的，并且在 `b`{.Agda} 处的字母表上良构，由它推出结论 `Target`{.Agda}。
<!--ja-->
`viaSlot`{.Agda} の型がその場合を述べる。`c`{.Agda} の項目を含み、閉じていて、`b`{.Agda} のアルファベット上で整形式である集合 `C`{.Agda} から、結論 `Target`{.Agda} が得られる。
<!--/-->

```agda
    viaSlot : Σ[ C ∶ S ] ⟨ (C ∷ γ) ⊨ ((var (suc c) ∈̇ var zero)
                ∧̇ (closedAt zero ∧̇ shapedAt zero (suc b))) ⟩♯
            → Target
```

<!--en-->
Given the set `C`{.Agda} with its three facts, the decoding theorem `Decode.recover`{.Agda} applies at the numeral `k`{.Agda}. It needs the closure and shape witnesses `hcl`{.Agda} and `hsh`{.Agda}, the covering `onto`{.Agda}, and the membership of the entry in `C`{.Agda}, which we obtain from the first fact and the equation `qz`{.Agda}. Its answer is a formula `ψ`{.Agda} with the entry equal to its key, and `map♯`{.Agda} rewrites the equation into the form of `Target`{.Agda}.
<!--zh-->
给定集合 `C`{.Agda} 及其三个事实，解码定理 `Decode.recover`{.Agda} 在数码 `k`{.Agda} 处适用。它需要封闭与良构的见证 `hcl`{.Agda} 和 `hsh`{.Agda}、覆盖性 `onto`{.Agda}，以及该条目属于 `C`{.Agda}，后者由第一个事实和等式 `qz`{.Agda} 得到。它的回答是一条公式 `ψ`{.Agda}，使该条目等于它的键，`map♯`{.Agda} 再把等式改写成 `Target`{.Agda} 的形式。
<!--ja-->
集合 `C`{.Agda} とそれに関する三つの事実が与えられたら、復号定理 `Decode.recover`{.Agda} が数項 `k`{.Agda} で適用される。それには、閉性と整形式の証人 `hcl`{.Agda} と `hsh`{.Agda}、被覆性 `onto`{.Agda}、そして項目が `C`{.Agda} に属することが要る。最後のものは第一の事実と等式 `qz`{.Agda} から得る。その答えは、項目がその鍵に等しい論理式 `ψ`{.Agda} であり、`map♯`{.Agda} が等式を `Target`{.Agda} の形に書き換える。
<!--/-->

```agda
    viaSlot (C , (x∈C , (hcl , hsh))) = map♯
      (λ { (ψ , qψ) → ψ , (qz ∙ cong (pr (# k)) (sym qψ)) })
      (Decode.recover ι zero (suc b) (C ∷ γ) onto hcl hsh k z
        (subst (λ w → w ∈ᵗ C .fst) (qz ∙ sym (keyOf-fst k z)) x∈C))
```

<!--en-->
The pinned form is the general one at the environment that the naming binder makes. The introduction supplies `A`{.Agda} for the binder, with `refl`{.Agda} for its equation, and the elimination reads the binder off and hands what it holds to the general form.
<!--zh-->
钉住字母表的形式是一般形式在命名约束子所造出的环境中的实例。引入方向为约束子提供 `A`{.Agda}，并用 `refl`{.Agda} 提供它的等式；消去方向读出约束子，把它所持有的东西交给一般形式。
<!--ja-->
アルファベットを定数に固定した形は、命名の束縛子が作る環境での一般形である。導入は束縛子に `A`{.Agda} を、その等式に `refl`{.Agda} を与え、除去は束縛子を読み取って、それが持つものを一般形に渡す。
<!--/-->

```agda
  private
    witness-in : ∀ {n} (φ : Formula ⟪ A .fst ⟫ n)
               → ⟨ (keyS φ ∷ []) ⊨ hasWitness A ⟩♯
    witness-in φ = ∣ A , ( refl
      , witnessAt-in zero (suc zero) (A ∷ keyS φ ∷ []) φ refl refl ) ∣♯
```

<!--en-->
**Lemma** (`witness-out`{.Agda}) For an entry `x`{.Agda} that satisfies `hasWitness A`{.Agda} and is a pair of `# k`{.Agda} with something, `x`{.Agda} is merely the key of a formula over `A`{.Agda} at arity `k`{.Agda}.
<!--zh-->
**引理** (`witness-out`{.Agda}) 对满足 `hasWitness A`{.Agda} 且是 `# k`{.Agda} 与某物的对的条目 `x`{.Agda}，`x`{.Agda} 仅仅是元数 `k`{.Agda} 下一条以 `A`{.Agda} 为字母表的公式的键，这里的「仅仅」指层化存在量化。
<!--ja-->
**補題** (`witness-out`{.Agda}) `hasWitness A`{.Agda} を満たし、`# k`{.Agda} と何かの対である項目 `x`{.Agda} は、アリティ `k`{.Agda} での `A`{.Agda} 上の論理式の鍵であり、これは層化存在量化の意味で成り立つ。
<!--/-->

```agda
    witness-out : (x : S) → ⟨ (x ∷ []) ⊨ hasWitness A ⟩♯
                → (k : ℕ) (z : S) → x .fst ≡ pr (# k) (z .fst)
                → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ] (x .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis is a sheaf existential of a set equal to `A`{.Agda}, and `bind♯`{.Agda} opens it. The local function `viaCarrier`{.Agda} receives that set `B`{.Agda}, the equation `qB`{.Agda}, and the witness conjunct `hB`{.Agda}, and passes them to `witnessAt-out`{.Agda}.
<!--zh-->
**证明** 假设是关于等于 `A`{.Agda} 的集合的层化存在量化，`bind♯`{.Agda} 把它打开。局部函数 `viaCarrier`{.Agda} 接收这个集合 `B`{.Agda}、等式 `qB`{.Agda} 和见证合取项 `hB`{.Agda}，把它们交给 `witnessAt-out`{.Agda}。
<!--ja-->
**証明** 仮定は `A`{.Agda} に等しい集合についての層化存在量化であり、`bind♯`{.Agda} がそれを開く。局所関数 `viaCarrier`{.Agda} はその集合 `B`{.Agda}、等式 `qB`{.Agda}、証人の連言項 `hB`{.Agda} を受け取り、それらを `witnessAt-out`{.Agda} に渡す。
<!--/-->

```agda
    witness-out x hw k z qz = bind♯ hw viaCarrier
      where
```

<!--en-->
The type of `viaCarrier`{.Agda} states the case: a set `B`{.Agda} equal to the constant `A`{.Agda}, with `hasWitnessAt`{.Agda} for `B`{.Agda} and the entry, yields the conclusion.
<!--zh-->
`viaCarrier`{.Agda} 的类型陈述这一情形：等于常元 `A`{.Agda} 的集合 `B`{.Agda}，连同 `B`{.Agda} 与该条目的 `hasWitnessAt`{.Agda}，推出结论。
<!--ja-->
`viaCarrier`{.Agda} の型がその場合を述べる。定数 `A`{.Agda} に等しい集合 `B`{.Agda} と、`B`{.Agda} と項目についての `hasWitnessAt`{.Agda} から、結論が得られる。
<!--/-->

```agda
      viaCarrier : Σ[ B ∶ S ] ⟨ (B ∷ x ∷ [])
                     ⊨ ((var zero ≐ con A) ∧̇ hasWitnessAt zero (suc zero)) ⟩♯
                 → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ k ] (x .fst ≡ (keyS ψ) .fst)) ∥♯[ ℓ ]
      viaCarrier (B , (qB , hB)) =
        witnessAt-out zero (suc zero) (B ∷ x ∷ []) qB hB k z qz
```

<!--en-->
## The set at every arity

The class we want is described by a null proposition. It says that a set is merely the key of some formula over the alphabet, at some arity.

**Definition** (`IsKeyOverAny`{.Agda}) The proposition `IsKeyOverAny x`{.Agda} is the sheaf existential, over an arity `n`{.Agda} and a formula `ψ`{.Agda} at that arity, of the equation of `x`{.Agda} with the key of `ψ`{.Agda}. It is a null proposition by `null∥∥♯`{.Agda}, so it is an element of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
## 每个元数下的集合

我们想要的类由一个零化命题描述。它说，一个集合仅仅是某个元数下某条以该字母表为常元的公式的键。

**定义** (`IsKeyOverAny`{.Agda}) 命题 `IsKeyOverAny x`{.Agda} 是关于元数 `n`{.Agda} 与该元数下的公式 `ψ`{.Agda} 的层化存在量化，内容是 `x`{.Agda} 与 `ψ`{.Agda} 的键相等。由 `null∥∥♯`{.Agda}，它是零化命题，因此是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的元素。
<!--ja-->
## すべてのアリティでの集合

求めるクラスは零化命題で記述される。それは、集合が、あるアリティでのアルファベット上のある論理式の鍵であることを、層化存在量化の意味で述べる。

**定義** (`IsKeyOverAny`{.Agda}) 命題 `IsKeyOverAny x`{.Agda} は、アリティ `n`{.Agda} とそのアリティでの論理式 `ψ`{.Agda} についての層化存在量化で、`x`{.Agda} が `ψ`{.Agda} の鍵に等しいことを述べる。`null∥∥♯`{.Agda} により零化命題なので、`hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の要素である。
<!--/-->

```agda
  IsKeyOverAny : S → hProp♯ ℓ (ℓ-suc ℓ)
  IsKeyOverAny x =
    ∥ (Σ[ n ∶ ℕ ] Σ[ ψ ∶ Formula ⟪ A .fst ⟫ n ] (x .fst ≡ (keyS ψ) .fst)) ∥♯ₚ[ ℓ ]
    , null∥∥♯ _
```

<!--en-->
**Construction** (`AllCodes`{.Agda}) The set of all codes is the one that separation returned. It is opaque, so the facts exported below are all that a later chapter can use. Only the facts that read the separation need to sit inside the opaque block; the converse direction and the equations it composes can sit outside.
<!--zh-->
**构造** (`AllCodes`{.Agda}) 全体码之集就是分离所返回的那个集合。它是不透明的，所以后面的章节只能使用下面导出的事实。只有读取分离的那些事实需要放在不透明块之内；反方向的事实和由它们复合出的等式可以放在块外。
<!--ja-->
**構成** (`AllCodes`{.Agda}) すべての符号の集合は、分出が返した集合である。これは不透明なので、以後の章が使えるのは以下で公開される事実だけである。分出を読む事実だけが不透明ブロックの中に置かれればよく、逆向きの事実とそれらが合成する等式は外に置ける。
<!--/-->

```agda
  opaque
    AllCodes : S
    AllCodes = sepAny .fst .fst
```

<!--en-->
**Lemma** (`key∈AllCodes`{.Agda}) The key of every formula belongs to `AllCodes`{.Agda}, at every arity.
<!--zh-->
**引理** (`key∈AllCodes`{.Agda}) 每条公式的键，在每个元数下，都属于 `AllCodes`{.Agda}。
<!--ja-->
**補題** (`key∈AllCodes`{.Agda}) すべての論理式の鍵は、すべてのアリティで `AllCodes`{.Agda} に属する。
<!--/-->

```agda
    key∈AllCodes : ∀ {n} (φ : Formula ⟪ A .fst ⟫ n) → ⟨ keyS φ ∈ˢ AllCodes ⟩♯
```

<!--en-->
**Proof** By the specification of the separated set, membership in `AllCodes`{.Agda} is membership in the superset together with satisfaction of `isCodeAny`{.Agda}. The first is `smallAny`{.Agda}. The second has two parts: the arity condition, by `arityNumAtL-in`{.Agda} at the numeral of `n`{.Agda} and the code of `φ`{.Agda}, and the witness condition, by `witness-in`{.Agda}.
<!--zh-->
**证明** 由被分离出的集合的规格，属于 `AllCodes`{.Agda} 就是属于超集并且满足 `isCodeAny`{.Agda}。前者由 `smallAny`{.Agda} 给出。后者有两部分：元数条件，由 `arityNumAtL-in`{.Agda} 在 `n`{.Agda} 的数码和 `φ`{.Agda} 的码处给出；见证条件，由 `witness-in`{.Agda} 给出。
<!--ja-->
**証明** 分出された集合の仕様により、`AllCodes`{.Agda} への所属は、上位集合への所属と `isCodeAny`{.Agda} の充足の連言である。上位集合への所属は `smallAny`{.Agda} が与える。`isCodeAny`{.Agda} の充足は二つの部分からなる。アリティの条件は、`n`{.Agda} の数項と `φ`{.Agda} の符号での `arityNumAtL-in`{.Agda} により、証人の条件は `witness-in`{.Agda} による。
<!--/-->

```agda
    key∈AllCodes {n} φ = subst ⟨_⟩♯ (sym (sepAny .fst .snd (keyS φ)))
      ( smallAny .snd (n , φ)
      , ( arityNumAtL-in zero (keyS φ ∷ []) n (codeS φ) refl
        , witness-in φ ) )
```

<!--en-->
**Lemma** (`AllCodes-out`{.Agda}) Every member of `AllCodes`{.Agda} is merely the key of a formula over the alphabet.
<!--zh-->
**引理** (`AllCodes-out`{.Agda}) `AllCodes`{.Agda} 的每个成员仅仅是以该字母表为常元的某条公式的键，这里的「仅仅」指层化存在量化。
<!--ja-->
**補題** (`AllCodes-out`{.Agda}) `AllCodes`{.Agda} の各要素は、アルファベット上のある論理式の鍵であり、これは層化存在量化の意味で成り立つ。
<!--/-->

```agda
    AllCodes-out : (x : S) → ⟨ x ∈ˢ AllCodes ⟩♯ → ⟨ IsKeyOverAny x ⟩♯
```

<!--en-->
**Proof** The specification gives the satisfaction `sat`{.Agda} of `isCodeAny`{.Agda} at `x`{.Agda}. Its first conjunct, through `arityNumAtL-out`{.Agda}, yields a number `k`{.Agda} and a set `z`{.Agda} with `x`{.Agda} equal to their pair. Its second conjunct, through `witness-out`{.Agda} at this arity, yields a formula `ψ`{.Agda} with `x`{.Agda} equal to its key. The result is the pair of `k`{.Agda} and `ψ`{.Agda}.
<!--zh-->
**证明** 规格给出 `x`{.Agda} 处 `isCodeAny`{.Agda} 的满足关系 `sat`{.Agda}。它的第一个合取项经 `arityNumAtL-out`{.Agda}，给出数 `k`{.Agda} 与集合 `z`{.Agda}，使 `x`{.Agda} 等于它们的对。第二个合取项经此元数处的 `witness-out`{.Agda}，给出公式 `ψ`{.Agda}，使 `x`{.Agda} 等于它的键。结果是 `k`{.Agda} 与 `ψ`{.Agda} 的对。
<!--ja-->
**証明** 仕様が `x`{.Agda} での `isCodeAny`{.Agda} の充足 `sat`{.Agda} を与える。その第一の連言項は `arityNumAtL-out`{.Agda} を通して、`x`{.Agda} が対に等しい数 `k`{.Agda} と集合 `z`{.Agda} を与える。第二の連言項はこのアリティでの `witness-out`{.Agda} を通して、`x`{.Agda} がその鍵に等しい論理式 `ψ`{.Agda} を与える。結果は `k`{.Agda} と `ψ`{.Agda} の対である。
<!--/-->

```agda
    AllCodes-out x x∈ = bind♯
      (arityNumAtL-out zero (x ∷ []) (sat .fst))
      (λ { (k , z , qz) → map♯ (λ { (ψ , q) → k , ψ , q })
        (witness-out x (sat .snd) k z qz) })
      where
```

<!--en-->
The local definition `sat`{.Agda} reads the specification of the separated set at `x`{.Agda}, and takes the satisfaction component of the membership.
<!--zh-->
局部定义 `sat`{.Agda} 在 `x`{.Agda} 处读取被分离出的集合的规格，并取成员关系的满足关系分量。
<!--ja-->
局所定義 `sat`{.Agda} は、`x`{.Agda} での分出された集合の仕様を読み、所属の充足の成分を取る。
<!--/-->

```agda
      sat : ⟨ (x ∷ []) ⊨ isCodeAny A ⟩♯
      sat = subst ⟨_⟩♯ (sepAny .fst .snd x) x∈ .snd
```

<!--en-->
**Lemma** (`AllCodes-in`{.Agda}) Conversely, every set that is merely the key of a formula belongs to `AllCodes`{.Agda}.
<!--zh-->
**引理** (`AllCodes-in`{.Agda}) 反过来，每个仅仅是某条公式的键的集合都属于 `AllCodes`{.Agda}，这里的「仅仅」指层化存在量化。
<!--ja-->
**補題** (`AllCodes-in`{.Agda}) 逆に、論理式の鍵であるような集合は、層化存在量化の意味でそうであれば、`AllCodes`{.Agda} に属する。
<!--/-->

```agda
  AllCodes-in : (x : S) → ⟨ IsKeyOverAny x ⟩♯ → ⟨ x ∈ˢ AllCodes ⟩♯
```

<!--en-->
**Proof** The goal is a membership, hence a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential. Given an arity `n`{.Agda}, a formula `ψ`{.Agda} and an equation of `x`{.Agda} with the key of `ψ`{.Agda}, `key∈AllCodes`{.Agda} gives the membership of the key, and the equation moves it to `x`{.Agda}. Together with `AllCodes-out`{.Agda}, this says that `AllCodes`{.Agda} has exactly the keys of the formulas over the alphabet, at every arity.
<!--zh-->
**证明** 目标是成员关系，因而是零化命题，所以 `recΩ`{.Agda} 可以消去层化存在量化。给定元数 `n`{.Agda}、公式 `ψ`{.Agda}，以及 `x`{.Agda} 等于 `ψ`{.Agda} 的键的等式，`key∈AllCodes`{.Agda} 给出该键的成员关系，等式把它搬到 `x`{.Agda}。与 `AllCodes-out`{.Agda} 合起来，这说明 `AllCodes`{.Agda} 在每个元数下恰含以该字母表为常元的公式的键。
<!--ja-->
**証明** 目標は所属で零化命題なので、`recΩ`{.Agda} が層化存在量化を除去する。アリティ `n`{.Agda}、論理式 `ψ`{.Agda}、そして `x`{.Agda} が `ψ`{.Agda} の鍵に等しいという等式が与えられたら、`key∈AllCodes`{.Agda} がその鍵の所属を与え、等式がそれを `x`{.Agda} へ移す。`AllCodes-out`{.Agda} とあわせて、`AllCodes`{.Agda} がちょうど、アルファベット上の論理式の鍵を、すべてのアリティで含むことが分かる。
<!--/-->

```agda
  AllCodes-in x = recΩ (x ∈ˢ AllCodes)
    (λ { (n , ψ , q) →
      subst (λ w → w ∈ᵗ AllCodes .fst) (sym q) (key∈AllCodes ψ) })
```
</div>
</details>

<!--en-->
## Recap

The set `AllCodes`{.Agda} is built in two steps: a superset that holds the key of every formula over the alphabet, from `smallDom`{.Agda}, and a separation by `isCodeAny`{.Agda}, whose two conjuncts say that the first coordinate is an arity numeral and that the entry lies in a closed, well-shaped witness set. Its members are exactly the keys of the formulas over the alphabet, at every arity, by `AllCodes-out`{.Agda} and `AllCodes-in`{.Agda}. The next chapter writes a bounded formula that describes a closed domain of formula codes.
<!--zh-->
## 小结

集合 `AllCodes`{.Agda} 分两步构造：由 `smallDom`{.Agda} 得到一个含有该字母表上每条公式的键的超集，再用 `isCodeAny`{.Agda} 作分离，它的两个合取项说第一坐标是元数数码，且该条目属于一个封闭而良构的见证集合。由 `AllCodes-out`{.Agda} 与 `AllCodes-in`{.Agda}，它的成员恰是该字母表上的公式在每个元数下的键。下一章写出一条描述封闭的公式码定义域的有界公式。
<!--ja-->
## まとめ

集合 `AllCodes`{.Agda} は二段階で構成される。`smallDom`{.Agda} から、アルファベット上のすべての論理式の鍵を含む上位集合を得て、次に `isCodeAny`{.Agda} で分出する。その二つの連言項は、第一座標がアリティの数項であること、項目が閉じた整形式の証人の集合に属することを述べる。`AllCodes-out`{.Agda} と `AllCodes-in`{.Agda} により、その要素はアルファベット上の論理式の鍵にちょうど一致し、これはすべてのアリティで成り立つ。次の章は、閉じた論理式符号の定義域を記述する有界な論理式を書く。
<!--/-->
