```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Strict well-orders and least-element search
<!--zh-->
# 严格良序与最小元搜索
<!--ja-->
# 狭義整列順序と最小要素の探索
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
The carrier of the order and the order relation itself need not sit at the same universe level: a relation may be valued at the fixed level `ℓ-suc ℓ`{.Agda}, one above the module's level parameter `ℓ`{.Agda}, while its carrier lives at any level. This separation is a matter of generality, not of the mathematics of the search; the least-element argument below uses the two levels only to state at which level it asks its questions.

Two mathematical notions then do the work, each in its sheafified form. Well-foundedness is phrased through the accessibility predicate `Sheafified.Acc♯`{.Agda}: an element is accessible when every strictly smaller element is accessible in turn, and accessibility may also be glued along irrefutable propositions. A relation is well founded when every element is accessible. These accessibility certificates are what license the recursive descent of the search. Trichotomy, in turn, is the comparison data that makes least witnesses unique; it is now stated as a sheaf existential, which records that one of the three outcomes holds without choosing which. The natural-number order supplies both notions already in plain form, so its instance requires assembly rather than a fresh proof: ordinary accessibility is converted into `Sheafified.Acc♯`{.Agda}, and a decided comparison is wrapped as a sheaf existential.
<!--zh-->
序的载体与序关系本身不必处在同一宇宙等级：关系可以取值于固定等级 `ℓ-suc ℓ`{.Agda}，即本模块的等级参数 `ℓ`{.Agda} 的下一级，而载体住在任意等级。这种区分只关乎一般性，与搜索的数学无关；下文的最小元论证只用这两个等级来说明它在哪个等级提出问题。

随后真正工作的是两个数学概念，它们都取层化的形式。良基性通过可及性谓词 `Sheafified.Acc♯`{.Agda} 表述：一个元素可及，意思是每个严格更小的元素也依次可及，并且可及性还可以沿不可反驳命题粘合；每个元素都可及时，关系是良基的。正是这些可及性证书为搜索的递归下降提供许可。三分律则是使极小见证唯一的比较数据；它现在表述为层化存在量化，只记录三种结果之一成立，而不选定是哪一种。自然数上的序已经以朴素形式具备这两个概念，因此它的实例只需组装而无需另证：普通的可及性被转换为 `Sheafified.Acc♯`{.Agda}，已判定的比较则被包装成层化存在量化。
<!--ja-->
順序の台と順序関係そのものは、同じ宇宙レベルに住む必要はない。関係は固定レベル `ℓ-suc ℓ`{.Agda}、すなわちこのモジュールのレベル引数 `ℓ`{.Agda} の一つ上で値をとり、台は任意のレベルに住んでいてよい。この区別は一般性の問題であって探索の数学とは無関係であり、以下の最小要素の議論は、問いをどのレベルで発するかを述べるためだけに二つのレベルを用いる。

そのうえで、実際に働くのは二つの数学的概念であり、どちらも層化された形をとる。整礎性は到達可能性の述語 `Sheafified.Acc♯`{.Agda} で表す。ある要素が到達可能とは、真に小さい各要素がさらに到達可能であることであり、到達可能性は反論不能な命題に沿って貼り合わせることもできる。すべての要素が到達可能なとき関係は整礎である。この到達可能性の証明書こそが、探索の再帰的降下を許すものである。三分律はその一方で、最小の証人の一意性を支える比較データであり、いまは層化存在量化として述べられる。これは三つの結果のうちどれかが成り立つことだけを記録し、どれであるかは選ばない。自然数上の順序はこの二つを素朴な形ですでに備えているため、その実例は組み立てだけで新たな証明を要しない。通常の到達可能性を `Sheafified.Acc♯`{.Agda} に変換し、判定済みの比較を層化存在量化として包めばよい。
<!--/-->

```agda
module L.WellOrder.Base {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; sepSheaf; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; ∥_∥♯ₚ[_]; null∥∥♯; extract )
open import Base.Resizing using ( NullResizing )
open import Base.ResizedLEM using ( module Classical )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
import FOL.Semantics as Semantics
```

<!--en-->

Suppose a property of natural numbers is known to hold of at least one number. Then it holds of a least number: among the witnesses there is a smallest one. For a general strict well-order, this chapter uses a descent from a known witness. If some strictly smaller element is still a witness, move down to it and repeat. If not, the current element is least. Well-foundedness of the order guarantees this descent cannot continue forever, so the process stops at a least witness.

This chapter turns that argument into a theorem for any strict well-order, not just the natural numbers. Two pieces of order data carry the proof. First, a comparison of two elements has three possible outcomes, strictly below, equal, or strictly above, and representing these outcomes as explicit data lets a proof reason by cases on them; since the comparison is available only as a sheaf existential, such a case analysis is carried out into a null proposition. This is what shows a least witness, once found, is unique, since two least witnesses cannot be strictly below each other. Second, well-foundedness is presented as a sheafified accessibility certificate for every element, and it is these certificates, handed down step by step by the induction principle, that let the descent be carried out inside type theory. Classical reasoning enters at one point only: at each step the search decides whether some smaller witness still exists. The search takes these decisions as a hypothesis, made inside the logic of null propositions, which suffices because the goal is a null proposition. No excluded middle or choice principle is assumed from outside. When the questions have small copies, the free excluded middle for such propositions decides them; otherwise internal excluded middle at the level of the questions does, and the module `Least`{.Agda} obtains it from a null-resizing parameter. The search first yields a sheaf existential of a least witness, and uniqueness then extracts an actual element.

The chapter first defines comparison data, then states the order laws together, then proves that being least is a proposition and that least witnesses exist, and extracts an actual least element from them. It closes by assembling the strict order on the natural numbers into an instance, so the search applies there concretely.
<!--zh-->

设自然数的一个性质至少对一个数成立。那么它对一个最小的数成立：见证之中必有最小者。对于一般的严格良序，本章采用从已知见证出发的下降论证：若仍有严格更小的元素满足该性质，就移到那里重复；若没有，当前元素即为最小。序的良基性保证这样的下降不可能永远继续，因此过程会停在某个最小见证处。

本章把这个论证推广成对任意严格良序成立的定理，而不只对自然数。两块序数据承担证明。其一，两个元素的比较有三种结果：严格小于、相等、严格大于；把这三种结果表示为显式数据，证明便可按情形推理；由于比较只以层化存在量化的形式给出，这样的分情形要落到零化命题上进行。这正说明极小见证一旦找到便唯一，因为两个极小见证不可能彼此严格更小。其二，良基性表述为每个元素的层化可及性证书，正是这些证书由归纳原理逐步下传，使下降得以在类型论中执行。经典推理只在一处进入：每一步都判定是否仍存在更小的见证。搜索把这些判定作为假设接受，判定在零化命题的逻辑之内作出，由于目标是零化命题，这就足够了。外部不假设任何排中律或选择原理。若这些问题有小副本，对这类命题免费的排中律就能判定它们；否则由问题所在等级上的内部排中律判定，而模块 `Least`{.Agda} 从一个零化命题降级参数得到它。搜索先给出极小见证的层化存在量化，再由唯一性提取出真正的元素。

本章先定义比较数据，再把序定律一并陈述，然后证明「是极小元」是命题且极小见证存在，再由此提取出真正的极小元，最后把自然数上的严格序组装成实例，使搜索在那里具体可用。
<!--ja-->

自然数のある性質が少なくとも一つの数で成り立つとする。すると、その性質は最小の数で成り立つ。証人のうちには最小のものがあるからである。一般の狭義整列順序に対して、本章は既知の証人からの降下を用いる。まだ真に小さい要素が性質を満たすならそこへ移って繰り返し、満たさなければ現在の要素が最小である。順序の整礎性がこの降下は永遠に続かないことを保証し、探索は最小の証人で止まる。

本章は、この議論を自然数だけでなく任意の狭義整列順序に対する定理にする。証明を支えるのは二つの順序のデータである。第一に、二つの要素の比較には真に小さい・等しい・真に大きいという三つの結果があり、これらを明示的なデータとして表せば証明は場合分けで推論できる。ただし比較は層化存在量化としてしか与えられないので、この場合分けは零化命題へ向けて行う。これが最小の証人の一意性を示すもので、二つの最小の証人は互いに真に小さいことはあり得ない。第二に、整礎性は各要素への層化された到達可能性の証明書として表され、この証明書を帰納原理によって一歩ごとに受け渡すことで、降下を型理論の中で実行できる。古典的な推論が入るのは一箇所だけである。各段階で、より小さい証人がまだ存在するかどうかを判定する。探索はこれらの判定を仮定として受け取り、判定は零化命題の論理の内部で行われる。ゴールが零化命題なので、それで足りる。外部からは排中律も選択原理も仮定しない。問いが小さな複製をもてば、そのような命題についての無償の排中律が判定する。そうでなければ問いのレベルの内部排中律が判定し、モジュール `Least`{.Agda} はそれを零化命題リサイズの引数から得る。探索はまず最小の証人の層化存在量化を与え、一意性によって実際の要素を取り出す。

本章はまず比較データを定義し、次に順序の法則をまとめて述べ、さらに「最小であること」が命題であることと最小の証人の存在を示し、そこから実際の最小要素を取り出し、最後に自然数上の狭義順序を実例として組み立てて、探索がそこで具体的に使えるようにする。
<!--/-->



<!--en-->
The search must also live with incomplete information. The hypothesis says only that the set of witnesses is merely inhabited, an inhabitant of the sheaf existential `∥_∥♯[_]`{.Agda}, and at each descent step the question whether some strictly smaller witness remains is again a mere existence statement, again a sheaf existential. Neither hands over a chosen witness, and neither needs to: a sheaf existential may be eliminated because the goal, itself a sheaf existential of a least element, is a null proposition. A classical decision enters precisely to turn each such existence question into a two-way decision, a proof or a refutation, valid inside the logic of null propositions.
<!--zh-->
搜索还必须与不完整的信息共处。假设只说见证的集合「仅仅非空」，即层化存在量化 `∥_∥♯[_]`{.Agda} 的一个居民；而每一步下降所问的「是否仍有严格更小的见证」同样是单纯存在陈述，也是层化存在量化。这两处都不交出被选定的见证，也不需要交出：层化存在量化之所以能消去，是因为目标，即极小见证的层化存在量化，本身是零化命题。经典判定恰好用来把每个这样的存在问题变成证明或反驳的两路判定，这种判定在零化命题的逻辑之内有效。
<!--ja-->
探索はさらに、不完全な情報のもとで行われなければならない。仮定が言うのは、証人の集合が「単に非空」であること、つまり層化存在量化 `∥_∥♯[_]`{.Agda} の住人が存在することだけである。また各降下段階で問われる「真に小さい証人がまだ残っているか」も、やはり単なる存在文であり、これも層化存在量化である。どちらも選ばれた証人を手渡すわけではなく、手渡す必要もない。層化存在量化の除去が許されるのは、目標である最小の証人の層化存在量化がそれ自体零化命題だからである。古典的な判定が入るのはまさに、そのような存在の問いを証明か反証かへの二路判定に変える箇所であり、この判定は零化命題の論理の内部で有効である。
<!--/-->

```agda
open import Cubical.Induction.WellFounded using ( Acc; acc )
open import Cubical.Data.Nat.Order using ( _<_; <-trans; ¬m<m; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
```

<!--en-->
This logical situation fixes the order of the proof. Before the descent consumes the merely inhabited hypothesis, we first show that leastness at a point is a proposition and that the total type of least witnesses is also a proposition, for a carrier that is a set and a sheaf. Trichotomy supplies the path between any two candidates, as a case analysis into the null proposition stating that they are equal, while impossible strict comparisons are discharged by their minimality. Only after that uniqueness argument can the sheaf existential of least witnesses be turned into an actual element.
<!--zh-->
这个逻辑情形决定了证明的次序。在下降过程消耗仅仅非空的假设之前，先证明固定一点上的极小性是命题，并对本身是集合与[层]{.term-ref #sheaf}的载体证明极小见证的总类型也是命题。三分律给出任意两个候选之间的路径，做法是落到「二者相等」这一零化命题上分情形；而与极小性冲突的严格比较则被排除。只有完成这段唯一性论证之后，极小见证的层化存在量化才能变成真正的元素。
<!--ja-->
この論理的状況が証明の順序を定める。降下が単に非空であるという仮定を消費する前に、まず固定した点での最小性が命題であり、台が集合かつ層であるとき最小の証人の全体型も命題であることを示す。三分律は、二つが等しいという零化命題へ向けた場合分けによって、任意の二候補の間のパスを与え、最小性と両立しない狭義比較は排除される。この一意性の議論を終えて初めて、最小の証人の層化存在量化から実際の要素を取り出せる。
<!--/-->

<!--en-->
## Trichotomy, as data

Comparing two elements of a strict well-order has three possible outcomes, and later proofs need to reason by cases on which outcome occurred. We therefore represent the comparison as an inductive type with three constructors, each carrying its own evidence: a proof of the strict relation in one direction, an equality, or a proof in the other direction. Because the three alternatives are constructor tags rather than a nested sum of types, a proof can inspect the comparison directly and name the case it is in. Each of the three types may live at its own universe level, and the comparison type lands at the maximum of the three.
<!--zh-->
## 作为数据的三歧

比较严格良序的两个元素有三种可能结果，后续证明需要按出现的结果分情形推理。因此我们把比较表示为带三个构造子的归纳类型，各构造子携带自己的证据：一个方向严格关系的证明、一个相等，或另一方向的证明。由于三个选项是构造子标签而非嵌套的和类型，证明可以直接检查比较并指出自己所在的情形。三个类型各自可处于自己的宇宙等级，比较类型落在三者的最大等级。
<!--ja-->
## データとしての三分律

狭義整列順序の二つの要素の比較には三つの可能的な結果があり、後の証明はどの結果が起きたかで場合分けして推論する必要がある。そこで比較を、三つの構成子をもつ帰納型として表す。各構成子はそれぞれの証拠、すなわち一方方向の狭義関係の証明、等式、あるいは他方方向の証明をデータとしてもたせる。三つの選択肢は入れ子の直和ではなく構成子のタグとして表されるため、証明は比較を直接検査し、自分がどの場合にいるかを名指せる。三つの型はそれぞれ独自の宇宙レベルに住んでよく、比較型は三つの最大値に住む。
<!--/-->

<!--en-->
The three constructors `lt`, `eq` and `gt` correspond to the three outcomes. The equality branch carries a proof of the path `a ≡ b`{.Agda} between the carrier elements, rather than returning a bare tag that merely reports equality. For the natural-number example this type will be filled by translating the library's three-way decision on `a ≟ b`{.Agda}, constructor by constructor.
<!--zh-->
三个构造子 `lt`、`eq`、`gt` 对应三种结果。相等分支携带载体元素之间路径 `a ≡ b`{.Agda} 的证明，而不是只返回一个报告相等的标签。对自然数例子，这个类型将通过把库中对 `a ≟ b`{.Agda} 的三路判定逐构造子翻译来填充。
<!--ja-->
三つの構成子 `lt`、`eq`、`gt` が三つの結果に対応する。等号の分岐は、等しいと報告するだけのタグではなく、台の要素間のパス `a ≡ b`{.Agda} の証明を運ぶ。自然数の例では、この型はライブラリの `a ≟ b`{.Agda} に対する三路判定を構成子ごとに翻訳して埋められる。
<!--/-->

```agda
data Tri {ℓ₁ ℓ₂ ℓ₃ : Level} (A : Type ℓ₁) (B : Type ℓ₂) (C : Type ℓ₃)
       : Type (ℓ-max ℓ₁ (ℓ-max ℓ₂ ℓ₃)) where
  lt : A → Tri A B C
  eq : B → Tri A B C
  gt : C → Tri A B C
```

<!--en-->
**Lemma** (`triDec`{.Agda}) For an irreflexive and transitive relation, a comparison decides the strict relation in one direction. The `lt` outcome is a proof of `a ≺ b`{.Agda}. In the `eq` outcome, `a ≺ b`{.Agda} transported along `e`{.Agda} would contradict irreflexivity at `b`{.Agda}. In the `gt` outcome, `a ≺ b`{.Agda} and `b ≺ a`{.Agda} would give `a ≺ a`{.Agda} by transitivity.
<!--zh-->
**引理** (`triDec`{.Agda}) 对非自反且传递的关系，一次比较判定一个方向上的严格关系。`lt` 结果就是 `a ≺ b`{.Agda} 的证明。`eq` 结果中，沿 `e`{.Agda} 搬运的 `a ≺ b`{.Agda} 会与 `b`{.Agda} 处的非自反性矛盾。`gt` 结果中，`a ≺ b`{.Agda} 与 `b ≺ a`{.Agda} 由传递性会给出 `a ≺ a`{.Agda}。
<!--ja-->
**補題** (`triDec`{.Agda}) 非反射的かつ推移的な関係について、比較は一方向の狭義関係を判定する。`lt` の結果は `a ≺ b`{.Agda} の証明である。`eq` の結果では、`e`{.Agda} に沿って運んだ `a ≺ b`{.Agda} が `b`{.Agda} での非反射性に矛盾する。`gt` の結果では、`a ≺ b`{.Agda} と `b ≺ a`{.Agda} から推移性により `a ≺ a`{.Agda} が得られてしまう。
<!--/-->

```agda
triDec : ∀ {ℓa ℓr} {A : Type ℓa} (_≺_ : A → A → Type ℓr) → ((a : A) → a ≺ a → ⊥₀)
       → ((a b c : A) → a ≺ b → b ≺ c → a ≺ c) → (a b : A) → Tri (a ≺ b) (a ≡ b) (b ≺ a) → (a ≺ b) ⊎ (a ≺ b → ⊥₀)
triDec _≺_ irr trans a b (lt h) = inl h
triDec _≺_ irr trans a b (eq e) = inr λ h → irr b (subst (_≺ b) e h)
triDec _≺_ irr trans a b (gt g) = inr λ h → irr a (trans a b a h g)
```

<!--en-->
## The bundle

A strict well-order is not just a relation: it is a relation together with the laws that make least-element search work. We gather the relation, trichotomy, irreflexivity, transitivity and well-foundedness into a single record `SWO♯`{.Agda} over a carrier `A`{.Agda}. The superscript `♯`{.Agda} after a name marks the layer of null propositions and sheaves: trichotomy is stated with the sheaf existential and well-foundedness with sheafified accessibility. Naming this interface keeps all later constructions independent of how any particular order happens to be built; the natural-number order given later in this chapter and any other instance supply the same five fields. The carrier and the relation may sit at different universe levels: `A`{.Agda} lives at level `ℓc`{.Agda}, while the relation takes values in `Type (ℓ-suc ℓ)`{.Agda}. Since the type of such relation values itself lies one universe higher, the record lives at `ℓ-max ℓc (ℓ-suc (ℓ-suc ℓ))`{.Agda}.
<!--zh-->
## 束

严格良序不只是一个关系：它是一个关系连同使最小元搜索得以运作的定律。我们把关系、三分律、非自反性、传递性与良基性收进载体 `A`{.Agda} 上的单一记录 `SWO♯`{.Agda}。名字后的上标 `♯`{.Agda} 标记零化命题与[层]{.term-ref #sheaf}这一侧：三分律用层化存在量化陈述，良基性用层化的可及性陈述。为这个接口命名，使后续构造不依赖任何具体序的构造方式；本章稍后给出的自然数序与其他实例都提供同样的五个字段。载体与关系可处于不同宇宙等级：`A`{.Agda} 住在等级 `ℓc`{.Agda}，关系取值于 `Type (ℓ-suc ℓ)`{.Agda}。由于这种关系值的类型本身位于高一级宇宙，记录位于 `ℓ-max ℓc (ℓ-suc (ℓ-suc ℓ))`{.Agda}。
<!--ja-->
## 狭義整列順序の構造

狭義整列順序は単なる関係ではない。最小要素探索を機能させる法則を伴った関係である。関係、三分律、非反射性、推移性、整礎性を、台 `A`{.Agda} の上の単一のレコード `SWO♯`{.Agda} にまとめる。名前の後に付く上付きの `♯`{.Agda} は、零化命題と層の側面を表す。ここでは三分律を層化存在量化で、整礎性を層化された到達可能性で述べる。このインターフェースに名前を与えることで、以後の構成は特定の順序の作られ方に依存しなくなる。本章の後半で与える自然数の順序も他の実例も、同じ五つのフィールドを供給する。台と関係は異なる宇宙レベルに住んでよく、`A`{.Agda} はレベル `ℓc`{.Agda} に住み、関係は `Type (ℓ-suc ℓ)`{.Agda} に値をとる。このような関係値の型そのものは一つ上の宇宙に住むため、レコードは `ℓ-max ℓc (ℓ-suc (ℓ-suc ℓ))`{.Agda} に住む。
<!--/-->

<!--en-->
The first two fields are the relation and its trichotomy. For any two elements `a`{.Agda} and `b`{.Agda}, `tri∙`{.Agda} returns a sheaf existential of comparison data: it records, inside the logic of null propositions, that one of `a <∙ b`{.Agda}, a path `a ≡ b`{.Agda}, or `b <∙ a`{.Agda} holds, without choosing which. A null goal can be proved by cases on it through `rec♯`{.Agda}. Trichotomy is what makes least elements unique later, since two candidates cannot be strictly below each other.
<!--zh-->
前两个字段是关系及其三分律。对任意两个元素 `a`{.Agda} 与 `b`{.Agda}，`tri∙`{.Agda} 返回比较数据的层化存在量化：它在零化命题的逻辑之内记录 `a <∙ b`{.Agda}、路径 `a ≡ b`{.Agda}、`b <∙ a`{.Agda} 三者之一成立，而不选定是哪一个。零化的目标可以通过 `rec♯`{.Agda} 对它分情形来证明。三分律正是稍后极小元唯一性的来源，因为两个候选不可能彼此严格更小。
<!--ja-->
最初の二つのフィールドは関係とその三分律である。任意の二要素 `a`{.Agda} と `b`{.Agda} に対し、`tri∙`{.Agda} は比較データの層化存在量化を返す。これは零化命題の論理の内部で、`a <∙ b`{.Agda}、パス `a ≡ b`{.Agda}、`b <∙ a`{.Agda} のいずれかが成り立つことを記録するが、どれであるかは選ばない。零化命題であるゴールは、`rec♯`{.Agda} によってこれについての場合分けで証明できる。三分律は後で最小要素の一意性を支えるもので、二人の候補が互いに真に小さいことはあり得ない。
<!--/-->

```agda
record SWO♯ {ℓc : Level} (A : Type ℓc) : Type (ℓ-max ℓc (ℓ-suc (ℓ-suc ℓ))) where
  field
    _<∙_   : A → A → Type (ℓ-suc ℓ)
    tri∙   : (a b : A) → ∥ Tri (a <∙ b) (a ≡ b) (b <∙ a) ∥♯[ ℓ ]
    irr∙   : (a : A) → a <∙ a → ⊥₀
```

<!--en-->
The remaining three fields are the order laws. `irr∙`{.Agda} says no element is below itself, `trans∙`{.Agda} is transitivity, and `wf∙`{.Agda} asserts that every element of `A`{.Agda} is accessible for the relation in the sheafified sense. Accessibility is the inductive principle behind well-founded recursion: given `acc rs`{.Agda} at `a`{.Agda}, the function `rs`{.Agda} produces accessibility data for every smaller element. The sheafified version has further constructors that glue accessibility data along irrefutable propositions, so recursion into families of sheaves and induction into null propositions are available. It is precisely this supply, handed down step by step, that makes the descent in the search terminate.
<!--zh-->
其余三个字段是序定律。`irr∙`{.Agda} 说没有元素小于自身，`trans∙`{.Agda} 是传递性，而 `wf∙`{.Agda} 断言 `A`{.Agda} 的每个元素对该关系都是层化意义下可及的。可及性是良基递归背后的归纳原理：给定 `a`{.Agda} 处的 `acc rs`{.Agda}，函数 `rs`{.Agda} 对每个更小的元素给出可及性数据。层化的版本还有沿不可反驳命题粘合可及性数据的构造子，因此可以向[层]{.term-ref #sheaf}族递归、向零化命题归纳。正是这份逐步下传的供给使搜索中的下降得以终止。
<!--ja-->
残りの三つのフィールドは順序の法則である。`irr∙`{.Agda} はどの要素も自分自身より小さくないことを言い、`trans∙`{.Agda} は推移性、そして `wf∙`{.Agda} は `A`{.Agda} のすべての要素がこの関係について層化された意味で到達可能であると主張する。到達可能性は整礎再帰の背後にある帰納原理である。`a`{.Agda} における `acc rs`{.Agda} が与えられると、関数 `rs`{.Agda} はより小さい各要素に対して到達可能性のデータを生み出す。層化された版には、反論不能な命題に沿って到達可能性のデータを貼り合わせる構成子がさらにあり、層の族への再帰と零化命題への帰納が使える。段階ごとに受け渡されるこの供給こそが、探索の降下を停止させるものである。
<!--/-->

```agda
    trans∙ : (a b c : A) → a <∙ b → b <∙ c → a <∙ c
    wf∙    : Sheafified.WellFounded♯ _<∙_ ℓ
```

<!--en-->
## Least elements

Fix a strict well-order `w`{.Agda} on `A`{.Agda}. For a predicate `P`{.Agda} valued in null propositions, an element `a`{.Agda} is least for `P`{.Agda} when it satisfies `P`{.Agda} and no element satisfying `P`{.Agda} is strictly below it. Being least is a proposition, and so is the type of least elements as a whole once the carrier is a set and a sheaf: given two, trichotomy excludes both strict cases and forces equality. These two propositionhood facts are the hinge of the chapter. Together with the nullness of leastness, proved after the search, they are what lets the search below turn a merely inhabited subset into an actual least element.
<!--zh-->
## 极小元

固定 `A`{.Agda} 上的一个严格良序 `w`{.Agda}。对取值于零化命题的谓词 `P`{.Agda}，元素 `a`{.Agda} 是 `P`{.Agda} 的极小元，当它满足 `P`{.Agda} 且没有满足 `P`{.Agda} 的元素严格位于其下。「是极小元」是命题；当载体是集合并且是[层]{.term-ref #sheaf}时，「极小元」这个类型整体也是命题：给定两个，三歧排除两个严格情形并强制相等。这两条命题性事实是本章的关键。连同搜索之后证明的「极小性是零化命题」，正是它们让下文的搜索把仅仅非空的子集变成真正的极小元。
<!--ja-->
## 最小要素

`A`{.Agda} 上の狭義整列順序 `w`{.Agda} を固定する。零化命題の値をとる述語 `P`{.Agda} に対し、要素 `a`{.Agda} が `P`{.Agda} の最小要素であるとは、`P`{.Agda} を満たし、かつ `P`{.Agda} を満たす要素で真に `a`{.Agda} より小さいものが存在しないことである。最小であることは命題であり、台が集合かつ層であれば「最小要素」の型全体もそうである。二つ与えられれば、三分律が両方の真のケースを排除し、等しさを強制する。この二つの命題性の事実が本章の要である。探索のあとで示す最小性の零化性と合わせて、これらにより後の探索が、単に非空なだけの部分集合から実際の最小要素を取り出せるようになる。
<!--/-->

<!--en-->
The definition takes `P`{.Agda} as a family of `Ω♯⁺ ℓ`{.Agda}: each fiber is a truth value of the logic of null propositions, a proposition packaged with a certificate that it is a proposition and a proof that it is null. `⟨ P a ⟩♯`{.Agda} projects the underlying type, so `IsLeast P a`{.Agda} is the pair of a witness that `a`{.Agda} satisfies `P`{.Agda} and a function sending every other element `b`{.Agda}, together with a proof of `⟨ P b ⟩♯`{.Agda}, to a refutation of `b <∙ a`{.Agda}. Note that the leastness bound is required only of elements that actually satisfy the predicate; elements outside the subset may lie anywhere.
<!--zh-->
定义把 `P`{.Agda} 取为 `Ω♯⁺ ℓ`{.Agda} 值的族：每根纤维是零化命题逻辑的一个真值，即一个命题，连同「它是命题」的证书与「它是零化命题」的证明一起打包。`⟨ P a ⟩♯`{.Agda} 投影出底层类型，于是 `IsLeast P a`{.Agda} 是一个二元组：`a`{.Agda} 满足 `P`{.Agda} 的见证，加上一个函数，它把每个其他元素 `b`{.Agda} 连同 `⟨ P b ⟩♯`{.Agda} 的证明送到对 `b <∙ a`{.Agda} 的反驳。注意最小性约束只要求在实际满足谓词的元素上成立；子集之外的元素可以位于任何位置。
<!--ja-->
定義では `P`{.Agda} を `Ω♯⁺ ℓ`{.Agda} 値の族として取る。各ファイバーは零化命題の論理の真理値であり、命題に、それが命題であるという証明書と、それが零化命題であるという証明を添えて梱包したものである。`⟨ P a ⟩♯`{.Agda} が基礎型を射影するので、`IsLeast P a`{.Agda} は、`a`{.Agda} が `P`{.Agda} を満たすことの証人と、他の各要素 `b`{.Agda} を `⟨ P b ⟩♯`{.Agda} の証明とともに `b <∙ a`{.Agda} の反証へ送る関数との対である。最小性の条件が要求されるのは実際に述語を満たす要素についてだけであり、部分集合の外の要素はどこにあってもよいことに注意してほしい。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ {ℓc} A) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open SWO♯ w

  IsLeast : (A → Ω♯⁺ ℓ) → A → Type (ℓ-max ℓc (ℓ-suc ℓ))
  IsLeast P a = ⟨ P a ⟩♯ × ((b : A) → ⟨ P b ⟩♯ → b <∙ a → ⊥₀)

  isPropIsLeast : (P : A → Ω♯⁺ ℓ) (a : A) → isProp (IsLeast P a)
```

<!--en-->
Both components of `IsLeast P a`{.Agda} are propositions: the first by the certificate packed into `P a`{.Agda}, the second because a negation-valued function into propositions is propositional. Hence `IsLeast P a`{.Agda} is a proposition, by closing the pair under products of propositions.
<!--zh-->
`IsLeast P a`{.Agda} 的两个分量都是命题：第一个由打包进 `P a`{.Agda} 的证书保证，第二个是因为取值于命题的否定值函数是命题。于是借助「命题的二元组仍是命题」把配对闭合，`IsLeast P a`{.Agda} 是命题。
<!--ja-->
`IsLeast P a`{.Agda} の両成分は命題である。第一は `P a`{.Agda} に梱包された証明書により、第二は命題値を返す否定値関数が命題であることによる。したがって「命題の対は命題」という閉じ方により、`IsLeast P a`{.Agda} は命題である。
<!--/-->

```agda
  isPropIsLeast P a = isProp× (P a .fst .snd) (isPropΠ λ b → isPropΠ λ _ → isProp→ isProp⊥)
```

<!--en-->
For the total type of least elements, `Σ≡Prop`{.Agda} identifies two pairs as soon as their first components agree, provided the second is propositional; the remaining task, equating the first components, is carried out by `rec♯`{.Agda} and the auxiliary `decide`{.Agda}. This needs the carrier to be a set and a sheaf, so that the equation between two candidates is a null proposition.
<!--zh-->
对极小元的整体类型，`Σ≡Prop`{.Agda} 在第二分量是命题时，只要两个二元组的第一分量相等就识别它们；剩下的任务，即证明第一分量相等，由 `rec♯`{.Agda} 与辅助函数 `decide`{.Agda} 完成。这要求载体是集合并且是[层]{.term-ref #sheaf}，使得两个候选之间的等式是零化命题。
<!--ja-->
最小要素全体の型については、`Σ≡Prop`{.Agda} は第二成分が命題であるとき、第一成分が一致すれば二つの対を同一視する。残る課題である第一成分の一致の証明は、`rec♯`{.Agda} と補助関数 `decide`{.Agda} が行う。これには台が集合かつ層であることが要り、二候補の間の等式が零化命題になる。
<!--/-->

```agda
  isPropLeastOf : isSet A → isSheaf ℓ A → (P : A → Ω♯⁺ ℓ)
                → isProp (Σ[ a ∶ A ] IsLeast P a)
  isPropLeastOf setA sA P (m , pm , minm) (m' , pm' , minm') =
    Σ≡Prop (isPropIsLeast P) (rec♯ ((m ≡ m') , setA m m') nullPath decide (tri∙ m m'))
```

<!--en-->
To compare two least elements `m`{.Agda} and `m'`{.Agda}, we eliminate `tri∙ m m'`{.Agda}, a sheaf existential of `Tri`{.Agda}. The goal `m ≡ m'`{.Agda} is a proposition because `A`{.Agda} is a set, and it is null because `A`{.Agda} is a sheaf: `sepSheaf`{.Agda} says that two elements equal under an irrefutable hypothesis are equal. So `rec♯`{.Agda} applies.
<!--zh-->
为比较两个极小元 `m`{.Agda} 与 `m'`{.Agda}，我们消去 `tri∙ m m'`{.Agda}，它是 `Tri`{.Agda} 的层化存在量化。目标 `m ≡ m'`{.Agda} 是命题，因为 `A`{.Agda} 是集合；它是零化命题，因为 `A`{.Agda} 是[层]{.term-ref #sheaf}：`sepSheaf`{.Agda} 说在不可反驳的假设下相等的两个元素相等。于是 `rec♯`{.Agda} 适用。
<!--ja-->
二つの最小要素 `m`{.Agda} と `m'`{.Agda} を比較するために、`Tri`{.Agda} の層化存在量化である `tri∙ m m'`{.Agda} を除去する。目標 `m ≡ m'`{.Agda} は、`A`{.Agda} が集合なので命題であり、`A`{.Agda} が層なので零化命題である。`sepSheaf`{.Agda} は、反論不能な仮定のもとで等しい二つの要素が等しいことを述べる。したがって `rec♯`{.Agda} が使える。
<!--/-->

```agda
    where
    nullPath : isNull ℓ ((m ≡ m') , setA m m')
    nullPath Q d f = sepSheaf sA Q d m m' f
```

<!--en-->
The function `decide`{.Agda} inspects the three cases. If `m <∙ m'`{.Agda}, then `m'`{.Agda} is least and `m`{.Agda} satisfies the predicate, so `m`{.Agda} should not be strictly below `m'`{.Agda}: contradiction, via `⊥₀-rec`{.Agda}, which discharges any goal from an impossible case. The symmetric case is analogous. In the remaining case the comparison itself hands over the path `e : m ≡ m'`{.Agda}, which is returned directly. Together with `Σ≡Prop`{.Agda}, this proves `isPropLeastOf`{.Agda}: for a carrier that is a set and a sheaf, the type of least witnesses for `P`{.Agda} is a proposition, so leastness, once it exists, is unique.
<!--zh-->
函数 `decide`{.Agda} 检查三种情形。若 `m <∙ m'`{.Agda}，则 `m'`{.Agda} 是极小元而 `m`{.Agda} 满足谓词，于是 `m`{.Agda} 不应严格小于 `m'`{.Agda}：矛盾，经由 `⊥₀-rec`{.Agda}，它从不可能情形导出任何目标。对称情形类似。剩下的情形中比较本身交出路径 `e : m ≡ m'`{.Agda}，直接返回即可。结合 `Σ≡Prop`{.Agda}，这证明了 `isPropLeastOf`{.Agda}：对既是集合又是[层]{.term-ref #sheaf}的载体，`P`{.Agda} 的极小见证类型是命题，故极小性一旦存在便唯一。
<!--ja-->
関数 `decide`{.Agda} が三つの場合を検査する。`m <∙ m'`{.Agda} なら、`m'`{.Agda} は最小であり `m`{.Agda} は述語を満たすので、`m`{.Agda} が真に `m'`{.Agda} より小さいはずがない。矛盾である。これは不可能な場合から任意の目標を導く `⊥₀-rec`{.Agda} による。対称な場合も同様である。残る場合では、比較そのものがパス `e : m ≡ m'`{.Agda} を渡してくるので、それを直接返す。`Σ≡Prop`{.Agda} と合わせて、これが `isPropLeastOf`{.Agda} を証明する。台が集合かつ層であれば `P`{.Agda} の最小の証人の型は命題であり、したがって最小性は存在すれば一意である。
<!--/-->

```agda
    decide : Tri (m <∙ m') (m ≡ m') (m' <∙ m) → m ≡ m'
    decide (lt m<m') = ⊥₀-rec (minm' m pm m<m')
    decide (eq e)    = e
    decide (gt m'<m) = ⊥₀-rec (minm m' pm' m'<m)
```

<!--en-->
**Definition** (`Smaller`{.Agda}) At each element the search asks the question `Smaller P a`{.Agda}: whether there is, in the sheaf existential, an element strictly below `a`{.Agda} that still satisfies `P`{.Agda}. The comparison inside is itself taken in the sheaf existential, so the question is a null proposition at the level `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
**定义** (`Smaller`{.Agda}) 在每个元素处，搜索提出问题 `Smaller P a`{.Agda}：在层化存在量化之中，是否有严格位于 `a`{.Agda} 之下且仍满足 `P`{.Agda} 的元素。其中的比较本身也取层化存在量化，所以这个问题是等级 `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda} 上的零化命题。
<!--ja-->
**定義** (`Smaller`{.Agda}) 各要素で、探索は問い `Smaller P a`{.Agda} を発する。すなわち、層化存在量化の中で、真に `a`{.Agda} より下にあってなお `P`{.Agda} を満たす要素があるかどうかである。中の比較もまた層化存在量化でとるので、この問いはレベル `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda} の零化命題である。
<!--/-->

```agda
  Smaller : (P : A → Ω♯⁺ ℓ) → A → hProp (ℓ-max ℓc (ℓ-suc ℓ))
  Smaller P a = ∥ Σ[ b ∶ A ] (∥ b <∙ a ∥♯[ ℓ ] × ⟨ P b ⟩♯) ∥♯ₚ[ ℓ ]
```

<!--en-->
Here is the search itself, `leastExistsBy`{.Agda}. It takes a predicate `P`{.Agda}, a decision `dec`{.Agda} of the question `Smaller P a`{.Agda} at every element `a`{.Agda}, made in the sheaf existential, and a sheaf-existential inhabitant of the subset of witnesses, and returns a sheaf existential of a least witness together with its leastness data. The argument descends along the well-order: from any starting witness, ask whether some strictly smaller element still satisfies `P`{.Agda}. If yes, recurse there, which terminates because each recursion moves strictly down and accessibility is handed along. If no, the current element is least by definition. Each step needs a classical decision of a proposition built from the arbitrary predicate, and that is the only place classical reasoning enters. The search takes the decisions as its hypothesis `dec`{.Agda}, so that each consumer can supply them in the cheapest way available. They are usable here because the goal is null; the statement and the order laws themselves mention no excluded middle.
<!--zh-->
现在给出搜索本身，即 `leastExistsBy`{.Agda}。它取谓词 `P`{.Agda}，取在每个元素 `a`{.Agda} 处对问题 `Smaller P a`{.Agda} 在层化存在量化之中作出的判定 `dec`{.Agda}，以及见证子集的层化存在量化意义下的居民，返回极小见证的层化存在量化，连同其最小性数据。论证沿良序下降：从任一初始见证出发，问是否有严格更小的元素仍满足 `P`{.Agda}。若有，就在那里递归；由于每次递归严格向下移动且可及性逐步下传，这会终止。若无，则当前元素按定义即为极小。每一步都需要对由任意谓词构造的命题作经典判定，这正是经典推理进入的唯一位置。搜索把这些判定作为假设 `dec`{.Agda} 接受，使每个使用者都能以可用的最便宜方式提供它们。它们在这里可用是因为目标是零化命题；陈述本身与序定律都不涉及排中律。
<!--ja-->
これが探索そのもの、`leastExistsBy`{.Agda} である。述語 `P`{.Agda}、各要素 `a`{.Agda} での問い `Smaller P a`{.Agda} の層化存在量化の中での判定 `dec`{.Agda}、そして証人の部分集合の層化存在量化としての住人を受け取り、最小性のデータを伴った最小の証人の層化存在量化を返す。議論は整列順序に沿って降下する。任意の出発点の証人から、「より真に小さく `P`{.Agda} を満たす要素があるか」を問い、あればそこで再帰する。再帰のたびに真に下へ移動し、到達可能性が受け渡されるため、これは停止する。なければ、現在の要素が定義により最小である。各段階では任意の述語から構成される命題の古典的判定が必要であり、これが古典的推論が入る唯一の場所である。探索はこれらの判定を仮定 `dec`{.Agda} として受け取るので、利用する側は使えるうちで最も安い方法でそれを与えられる。ゴールが零化命題なのでここで使える。主張自体と順序の法則は排中律に触れない。
<!--/-->

<!--en-->
The elimination of the hypothesis is legitimate because the target is itself a sheaf existential of a least element, and a sheaf existential is a null proposition, so `rec♯`{.Agda} applies. Inside the elimination we may treat the merely inhabited subset as an actual starting witness with its certificate, and then begin the descent by sheafified induction along `wf∙`{.Agda}: the accessibility data `wf∙`{.Agda}, part of the bundle, is the fuel for the recursion. Note that the starting witness is arbitrary; the descent, not the choice of starting point, produces the least element.
<!--zh-->
对假设的消去是合法的，因为目标本身就是极小元的层化存在量化，而层化存在量化是零化命题，所以 `rec♯`{.Agda} 适用。在消去之内，可以把仅仅非空的子集当作一个确有的初始见证及其证书，然后沿 `wf∙`{.Agda} 以层化的归纳开始下降：作为束一部分的可及性数据 `wf∙`{.Agda} 正是递归的燃料。注意初始见证是任意的；产出极小元的是下降过程，而非起点的选取。
<!--ja-->
仮定の除去が正当なのは、目標がそれ自体最小要素の層化存在量化であり、層化存在量化は零化命題だからである。したがって `rec♯`{.Agda} が使える。除去の内側では、単に非空な部分集合を、実際の出発点の証人とその証明書として扱い、`wf∙`{.Agda} に沿った層化された帰納で降下を始められる。束の一部である到達可能性のデータ `wf∙`{.Agda} が再帰の燃料である。出発点の証人は任意であることに注意してほしい。最小要素を生み出すのは出発点の選択ではなく降下のほうである。
<!--/-->

```agda
  leastExistsBy : (P : A → Ω♯⁺ ℓ) → ((a : A) → ∥ ⟨ Smaller P a ⟩ ⊎ ⟨ ¬ Smaller P a ⟩ ∥♯[ ℓ ])
                → ∥ Σ[ a ∶ A ] ⟨ P a ⟩♯ ∥♯[ ℓ ] → ∥ Σ[ a ∶ A ] IsLeast P a ∥♯[ ℓ ]
  leastExistsBy P dec = rec♯ Goal (null∥∥♯ _) start
    where
```

<!--en-->
The auxiliary definitions fix what the descent proves. The proposition `Goal`{.Agda} is the sheaf existential of a least witness, the target of the whole descent.
<!--zh-->
这些辅助定义确定下降要证明什么。命题 `Goal`{.Agda} 是极小见证的层化存在量化，即整个下降的目标。
<!--ja-->
これらの補助定義は、降下が何を証明するのかを定める。命題 `Goal`{.Agda} は最小の証人の層化存在量化であり、降下全体の目標である。
<!--/-->

```agda
    Goal : hProp (ℓ-max ℓc (ℓ-suc ℓ))
    Goal = ∥ Σ[ m ∶ A ] IsLeast P m ∥♯ₚ[ ℓ ]
```

<!--en-->
The statement carried along the descent is `Z a`{.Agda}: if `a`{.Agda} satisfies `P`{.Agda}, then `Goal`{.Agda} holds.
<!--zh-->
沿下降携带的陈述是 `Z a`{.Agda}：若 `a`{.Agda} 满足 `P`{.Agda}，则 `Goal`{.Agda} 成立。
<!--ja-->
降下に沿って運ばれる主張は `Z a`{.Agda} である。`a`{.Agda} が `P`{.Agda} を満たすなら `Goal`{.Agda} が成り立つ、というものである。
<!--/-->

```agda
    Z : A → hProp (ℓ-max ℓc (ℓ-suc ℓ))
    Z a = P a .fst ⇒ Goal
```

<!--en-->
The induction along the well-order needs its motive to be null, and `nullZ`{.Agda} shows that every `Z a`{.Agda} is null, because its conclusion `Goal`{.Agda} is.
<!--zh-->
沿良序的归纳要求动机是零化命题，`nullZ`{.Agda} 证明每个 `Z a`{.Agda} 都是零化命题，因为它的结论 `Goal`{.Agda} 是。
<!--ja-->
整列順序に沿った帰納は、動機が零化命題であることを要求する。`nullZ`{.Agda} は、結論 `Goal`{.Agda} が零化命題なので、各 `Z a`{.Agda} も零化命題であることを示す。
<!--/-->

```agda
    nullZ : (a : A) → isNull ℓ (Z a)
    nullZ a Q d f p = null∥∥♯ _ Q d λ q → f q p
```

<!--en-->
The step function assumes the induction hypothesis `ih`{.Agda}, which gives `Z b`{.Agda} for every `b`{.Agda} strictly below `a`{.Agda}, and a proof `pa`{.Agda} that `a`{.Agda} satisfies `P`{.Agda}. The decision `dec a`{.Agda} of `Smaller P a`{.Agda} is eliminated by `rec♯`{.Agda} into the null goal, and each branch produces `Goal`{.Agda}.
<!--zh-->
步函数 `step`{.Agda} 假设归纳假设 `ih`{.Agda}，它对每个严格位于 `a`{.Agda} 之下的 `b`{.Agda} 给出 `Z b`{.Agda}，并假设 `pa`{.Agda} 证明 `a`{.Agda} 满足 `P`{.Agda}。`Smaller P a`{.Agda} 的判定 `dec a`{.Agda} 由 `rec♯`{.Agda} 消去到零化的目标中，两个分支都产生 `Goal`{.Agda}。
<!--ja-->
ステップ関数 `step`{.Agda} は、真に `a`{.Agda} より下の各 `b`{.Agda} に対して `Z b`{.Agda} を与える帰納法の仮定 `ih`{.Agda} と、`a`{.Agda} が `P`{.Agda} を満たすことの証明 `pa`{.Agda} を仮定する。`Smaller P a`{.Agda} の判定 `dec a`{.Agda} は `rec♯`{.Agda} で零化命題のゴールへ除去され、どちらの場合も `Goal`{.Agda} が作られる。
<!--/-->

```agda
    step : (a : A) → ((b : A) → b <∙ a → ⟨ Z b ⟩) → ⟨ Z a ⟩
    step a ih pa = rec♯ Goal (null∥∥♯ _) (⊎-rec descend stop) (dec a)
      where
```

<!--en-->
In the positive case, `descend`{.Agda} eliminates the sheaf existential `Smaller P a`{.Agda}, handing an element `b`{.Agda} with `P b`{.Agda} and a sheaf existential of `b <∙ a`{.Agda}; the goal is null, so `rec♯`{.Agda} eliminates the comparison too, and the induction hypothesis at `b`{.Agda} continues the descent.
<!--zh-->
肯定情形中，`descend`{.Agda} 消去层化存在量化 `Smaller P a`{.Agda}，交出满足 `P b`{.Agda} 的元素 `b`{.Agda} 以及 `b <∙ a`{.Agda} 的层化存在量化；目标是零化的，所以 `rec♯`{.Agda} 把这个比较也消去，`b`{.Agda} 处的归纳假设让下降继续。
<!--ja-->
肯定の場合、`descend`{.Agda} は層化存在量化 `Smaller P a`{.Agda} を除去し、`P b`{.Agda} を満たす要素 `b`{.Agda} と `b <∙ a`{.Agda} の層化存在量化を渡す。ゴールは零化命題なので `rec♯`{.Agda} がこの比較も除去し、`b`{.Agda} での帰納法の仮定が降下を続ける。
<!--/-->

```agda
      descend : ⟨ Smaller P a ⟩ → ⟨ Goal ⟩
      descend = rec♯ Goal (null∥∥♯ _) λ s →
        rec♯ Goal (null∥∥♯ _) (λ h → ih (s .fst) h (s .snd .snd)) (s .snd .fst)
```

<!--en-->
In the negative case, `stop`{.Agda} observes that no element below `a`{.Agda} satisfies `P`{.Agda}, so `a`{.Agda} itself, packaged by `∣_∣♯`{.Agda}, is least.
<!--zh-->
否定情形中，`stop`{.Agda} 发现 `a`{.Agda} 之下没有元素满足 `P`{.Agda}，所以 `a`{.Agda} 本身经 `∣_∣♯`{.Agda} 打包后就是极小的。
<!--ja-->
否定の場合、`stop`{.Agda} は `a`{.Agda} より下に `P`{.Agda} を満たす要素がないことを見て取り、`∣_∣♯`{.Agda} で包んだ `a`{.Agda} 自身が最小であるとする。
<!--/-->

```agda
      stop : ⟨ ¬ Smaller P a ⟩ → ⟨ Goal ⟩
      stop nsm = ∣ a , pa , (λ b pb b<a → nsm ∣ b , ∣ b<a ∣♯ , pb ∣♯) ∣♯
```

<!--en-->
Finally `start`{.Agda} feeds a starting witness to `Sheafified.induction`{.Agda}, which runs `step`{.Agda} along the sheafified accessibility `wf∙`{.Agda}. This is the descent step, and the accessibility data is what guarantees it cannot go on forever.
<!--zh-->
最后 `start`{.Agda} 把初始见证交给 `Sheafified.induction`{.Agda}，由它沿层化的可及性 `wf∙`{.Agda} 运行 `step`{.Agda}。这就是下降步，正是可及性数据保证它不会无限继续。
<!--ja-->
最後に `start`{.Agda} が出発点の証人を `Sheafified.induction`{.Agda} に渡し、それが層化された到達可能性 `wf∙`{.Agda} に沿って `step`{.Agda} を走らせる。これが降下の一段であり、これが無限に続かないことを保証するのは到達可能性のデータである。
<!--/-->

```agda
    start : Σ[ a ∶ A ] ⟨ P a ⟩♯ → ⟨ Goal ⟩
    start s = Sheafified.induction _<∙_ ℓ wf∙ Z nullZ step (s .fst) (s .snd)
```

<!--en-->
**Theorem** (`leastExists`{.Agda}) With internal excluded middle `em`{.Agda} for the propositions at the level `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda} where the questions are asked, every property that holds somewhere, in the sheaf existential, has a least witness, in the sheaf existential. The decisions are `em`{.Agda} applied to the questions `Smaller P a`{.Agda}.
<!--zh-->
**定理** (`leastExists`{.Agda}) 给定提出问题的等级 `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda} 上命题的内部排中律 `em`{.Agda}，每个在层化存在量化之中在某处成立的性质，在层化存在量化之中都有极小见证。所需的判定就是把 `em`{.Agda} 用于问题 `Smaller P a`{.Agda}。
<!--ja-->
**定理** (`leastExists`{.Agda}) 問いが発せられるレベル `ℓ-max ℓc (ℓ-suc ℓ)`{.Agda} の命題についての内部排中律 `em`{.Agda} があれば、層化存在量化の中でどこかで成り立つ性質はすべて、層化存在量化の中で最小の証人をもつ。判定は `em`{.Agda} を問い `Smaller P a`{.Agda} に適用したものである。
<!--/-->

```agda
  leastExists : ((Q : hProp (ℓ-max ℓc (ℓ-suc ℓ))) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]) → (P : A → Ω♯⁺ ℓ)
              → ∥ Σ[ a ∶ A ] ⟨ P a ⟩♯ ∥♯[ ℓ ] → ∥ Σ[ a ∶ A ] IsLeast P a ∥♯[ ℓ ]
  leastExists em P = leastExistsBy P (λ a → em (Smaller P a))
```

<!--en-->
Leastness is also null: `nullIsLeast`{.Agda} shows that `IsLeast P a`{.Agda} is a null proposition. Its first component is null because `P a`{.Agda} is, and its second is a refutation. An irrefutable hypothesis can be used to refute: if every proof of the hypothesis yields a contradiction, then the double negation that characterizes irrefutability yields one as well. The final extraction needs exactly this nullness, together with the uniqueness of least witnesses already proved.
<!--zh-->
最小性也是零化命题：`nullIsLeast`{.Agda} 证明 `IsLeast P a`{.Agda} 是零化命题。它的第一分量因 `P a`{.Agda} 是零化命题而是零化命题，第二分量是一个反驳；不可反驳的假设可用来作反驳：若该假设的每个证明都导出矛盾，刻画不可反驳性的双重否定也导出矛盾。最后的提取恰好需要这一零化性，以及前面已证明的极小见证的唯一性。
<!--ja-->
最小性もまた零化命題である。`nullIsLeast`{.Agda} は `IsLeast P a`{.Agda} が零化命題であることを示す。第一成分は `P a`{.Agda} が零化命題であることから零化命題となり、第二成分は反駁である。反論不能な仮定は反駁を作るのに使える。その仮定の各証明が矛盾を導くなら、反論不能性を特徴づける二重否定も矛盾を導く。最後の取り出しはまさにこの零化性と、すでに示した最小の証人の一意性を必要とする。
<!--/-->

```agda
  nullIsLeast : (P : A → Ω♯⁺ ℓ) (a : A) → isNull ℓ (IsLeast P a , isPropIsLeast P a)
  nullIsLeast P a Q d f =
    P a .snd Q d (λ q → f q .fst) , λ b pb b<a → d λ q → f q .snd b pb b<a
```

<!--en-->
**Construction** (`extractLeast`{.Agda}) On a carrier that is a set and a sheaf, the sheaf existential of a least witness yields an actual least element with its leastness data. Leastness is null, and the definite description `extract`{.Agda} needs in addition the uniqueness of least witnesses, which is `isPropLeastOf`{.Agda}: two least elements form equal pairs, and the first projection of that equality equates them.
<!--zh-->
**构造** (`extractLeast`{.Agda}) 在既是集合又是[层]{.term-ref #sheaf}的载体上，极小见证的层化存在量化给出真正的极小元及其最小性数据。最小性是零化命题，限定摹状词 `extract`{.Agda} 还需要极小见证的唯一性，这正是 `isPropLeastOf`{.Agda}：两个极小元构成的二元组相等，取这个等式的第一投影便得到它们相等。
<!--ja-->
**構成** (`extractLeast`{.Agda}) 集合かつ層である台の上では、最小の証人の層化存在量化から、実際の最小要素とその最小性のデータが得られる。最小性は零化命題であり、確定記述 `extract`{.Agda} はさらに最小の証人の一意性を必要とする。それが `isPropLeastOf`{.Agda} である。二つの最小要素の対は等しく、その等式の第一射影が二つの要素を等しくする。
<!--/-->

```agda
  extractLeast : isSet A → isSheaf ℓ A → (P : A → Ω♯⁺ ℓ)
               → ∥ Σ[ a ∶ A ] IsLeast P a ∥♯[ ℓ ] → Σ[ a ∶ A ] IsLeast P a
  extractLeast setA sA P = extract sA (λ a → IsLeast P a , isPropIsLeast P a) (nullIsLeast P)
    λ m m' lm lm' → cong (λ p → p .fst) (isPropLeastOf setA sA P (m , lm) (m' , lm'))
```
</div>
</details>

<!--en-->
The search so far yields only a sheaf existential of a least witness. The module `Least`{.Agda} turns it into data. It assumes null resizing `nr : NullResizing ℓ`{.Agda} and a carrier `A : Type (ℓ-suc ℓ)`{.Agda} that is a set and a sheaf, together with a strict well-order `w`{.Agda} on it.
<!--zh-->
到目前为止，搜索只给出极小见证的层化存在量化。模块 `Least`{.Agda} 把它变成数据。它假设零化命题降级 `nr : NullResizing ℓ`{.Agda}，以及一个既是集合又是[层]{.term-ref #sheaf}的载体 `A : Type (ℓ-suc ℓ)`{.Agda}，并在其上取一个严格良序 `w`{.Agda}。
<!--ja-->
ここまでの探索は最小の証人の層化存在量化を与えるだけである。モジュール `Least`{.Agda} はそれをデータに変える。零化命題リサイズ `nr : NullResizing ℓ`{.Agda} と、集合かつ層である台 `A : Type (ℓ-suc ℓ)`{.Agda}、およびその上の狭義整列順序 `w`{.Agda} を仮定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Least (nr : NullResizing ℓ) {A : Type (ℓ-suc ℓ)} (w : SWO♯ A)
             (setA : isSet A) (sA : isSheaf ℓ A) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The operation `leastOf`{.Agda} applies `leastExists`{.Agda} with internal excluded middle at the level `ℓ-suc ℓ`{.Agda} of the carrier, and then extracts with `extractLeast`{.Agda}. The questions need not have small copies, so the decisions come from null resizing: the decision of `Q`{.Agda} is the sheaf existential of its disjunction with its negation, a null goal, which `Classical.byCases nr`{.Agda} proves by cases on `Q`{.Agda}.
<!--zh-->
运算 `leastOf`{.Agda} 用载体所在等级 `ℓ-suc ℓ`{.Agda} 上的内部排中律应用 `leastExists`{.Agda}，再用 `extractLeast`{.Agda} 提取。这些问题未必有小副本，所以判定来自零化命题降级：`Q`{.Agda} 的判定是它与其否定之析取的层化存在量化，这是一个零化的目标，`Classical.byCases nr`{.Agda} 对 `Q`{.Agda} 分情形证明它。
<!--ja-->
演算 `leastOf`{.Agda} は、台のレベル `ℓ-suc ℓ`{.Agda} での内部排中律で `leastExists`{.Agda} を適用し、`extractLeast`{.Agda} で取り出す。問いは小さな複製をもつとは限らないので、判定は零化命題リサイズから得る。`Q`{.Agda} の判定はそれとその否定の選言の層化存在量化であり、零化命題であるこのゴールを `Classical.byCases nr`{.Agda} が `Q`{.Agda} についての場合分けで証明する。
<!--/-->

```agda
  leastOf : (P : A → Ω♯⁺ ℓ) → ∥ Σ[ a ∶ A ] ⟨ P a ⟩♯ ∥♯[ ℓ ] → Σ[ a ∶ A ] IsLeast w P a
  leastOf P t = extractLeast w setA sA P (leastExists w
    (λ Q → Classical.byCases nr Q ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ q → ∣ inl q ∣♯) (λ nq → ∣ inr nq ∣♯)) P t)
```

<!--en-->
Model-facing constructions normally need a narrower boundary. If `P`{.Agda} is supplied through `FormulaPredicate`{.Agda}, its formula, environment, and reading theorem travel with it, and the truth values are those of the logic of null propositions; `leastOfFormula`{.Agda} performs the same search but makes that definability evidence part of the theorem's input. Formula-facing code should call `leastOfFormula`{.Agda}.
<!--zh-->
面向模型的构造通常需要更窄的边界。若通过 `FormulaPredicate`{.Agda} 供给 `P`{.Agda}，它的公式、环境与读取定理便会随之同行，真值则取零化命题逻辑的真值；`leastOfFormula`{.Agda} 执行同样的搜索，但把这份可定义性证据纳入定理的输入。面向公式的代码应调用 `leastOfFormula`{.Agda}。
<!--ja-->
モデルに面する構成には通常、より狭い境界が要る。`P`{.Agda} を `FormulaPredicate`{.Agda} を通して与えれば、その論理式、環境、読み取り定理も一緒に運ばれ、真理値は零化命題の論理のものになる。`leastOfFormula`{.Agda} は同じ探索を行うが、この定義可能性の証拠を定理の入力の一部にする。論理式に面するコードは `leastOfFormula`{.Agda} を使うべきである。
<!--/-->

```agda
  leastOfFormula : ∀ {ℓk} {𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)}
      {K : Type ℓk} {ι : K → ZFStructure.S 𝒮} {P : A → Ω♯⁺ ℓ}
    → Semantics.FormulaPredicate 𝒮 (sheafTruth _) A K ι P
    → ∥ Σ[ a ∶ A ] ⟨ P a ⟩♯ ∥♯[ ℓ ] → Σ[ a ∶ A ] IsLeast w P a
  leastOfFormula {P = P} defined = leastOf P
```
</div>
</details>

<!--en-->
## The natural numbers, well-ordered

The usual strict order on the natural numbers satisfies all four laws of the bundle, and its well-foundedness follows by induction on the upper number. This section assembles `natOrder : SWO♯ {ℓ-zero} ℕ`{.Agda}. The library already supplies every ingredient about the usual order, so the bundle is assembled rather than proved: the relation, irreflexivity and transitivity come from the library, the well-foundedness is the library's plain accessibility converted into the sheafified one, and the trichotomy is the library's three-way decision procedure with its answer renamed into the chapter's constructors and wrapped as a sheaf existential. A decided comparison is the simplest instance of that weaker statement.

One genuine step remains. The order on the natural numbers lives at the bottom universe level, while the relation of a bundle is valued at the fixed level `ℓ-suc ℓ`{.Agda}; each comparison is therefore wrapped in `Lift`{.Agda}, which changes only where the type lives and nothing about its inhabitants.
<!--zh-->
## 自然数，良序化

自然数上的通常严格序满足束的全部四条定律，其良基性对上侧自然数作归纳即得。本节组装 `natOrder : SWO♯ {ℓ-zero} ℕ`{.Agda}。关于通常的序，库中已有全部所需材料，因此这个束只需组装而无需另行证明：关系、非自反性与传递性取自库，良基性是库的朴素可及性转换成层化的可及性，三分律则是库的三路判定程序、其答案按本章构造子重新命名，再包装成层化存在量化。已判定的比较正是这个较弱陈述最简单的实例。

剩下的一步是真正的调整。自然数上的序处在最底宇宙等级，而束的关系取值于固定等级 `ℓ-suc ℓ`{.Agda}；因此每次比较都要用 `Lift`{.Agda} 包一重，它只改变类型所在的等级，不改变其居民。
<!--ja-->
## 自然数の整列順序

自然数上の通常の狭義順序は束の四つの法則をすべて満たし、その整礎性は上側の自然数についての帰納で従う。この節では `natOrder : SWO♯ {ℓ-zero} ℕ`{.Agda} を組み立てる。通常の順序について必要な材料はすべてライブラリが供給するため、この束は証明するのではなく組み立てるだけである。関係・非反射性・推移性はライブラリのものを使い、整礎性はライブラリの素朴な到達可能性を層化されたものに変換し、三分律はライブラリの三路判定の手続きの答えを本章の構成子に名前を変え、層化存在量化として包んだものである。判定済みの比較は、この弱い主張のもっとも単純な実例である。

残る真の調整が一つある。自然数の順序は最低の宇宙レベルに住む一方、束の関係は固定レベル `ℓ-suc ℓ`{.Agda} で値をとる。そこで各比較を `Lift`{.Agda} で包む。これは型の住むレベルを変えるだけで、住人については何も変えない。
<!--/-->

<!--en-->
`liftAcc`{.Agda} transports accessibility data from the plain order to its lifted copy. Given `acc r`{.Agda} at `n`{.Agda}, it returns `acc`{.Agda} of a function that, from `m`{.Agda} below `n`{.Agda} in the lifted order, first unwraps the lifted proof with `lower`{.Agda} and recurses at `m`{.Agda}. This is structural recursion on the accessibility argument, the same pattern that lies behind the accessibility induction of the search, and it still concerns the library's plain `Acc`{.Agda}; the sheafified version is produced only in the `wf∙`{.Agda} field below. Note the two universe arguments of `Lift`{.Agda}: the source stays at zero and only the target is `ℓ-suc ℓ`{.Agda}.
<!--zh-->
`liftAcc`{.Agda} 把可及性数据从原本的序搬运到其抬升副本。给定 `n`{.Agda} 处的 `acc r`{.Agda}，它返回某个函数的 `acc`{.Agda}：该函数从抬升序中位于 `n`{.Agda} 之下的 `m`{.Agda} 出发，先用 `lower`{.Agda} 拆开抬升的证明，再在 `m`{.Agda} 处递归。这是对可及性参数的结构递归，也正是搜索所用可及性归纳背后的模式；它仍然针对库的朴素可及性 `Acc`{.Agda}，层化的版本只在下面的 `wf∙`{.Agda} 字段中产生。注意 `Lift`{.Agda} 的两个宇宙参数：源等级保持为零，只有目标等级是 `ℓ-suc ℓ`{.Agda}。
<!--ja-->
`liftAcc`{.Agda} は到達可能性のデータを元の順序からその持ち上げられたコピーへ運ぶ。`n`{.Agda} における `acc r`{.Agda} が与えられると、持ち上げられた順序で `n`{.Agda} より下の `m`{.Agda} に対し、まず `lower`{.Agda} で持ち上げられた証明をほどいてから `m`{.Agda} で再帰する関数の `acc`{.Agda} を返す。これは到達可能性の引数に対する構造的再帰であり、探索が用いる到達可能性の帰納の背後にあるのと同じパターンである。ここで扱うのはなおライブラリの素朴な `Acc`{.Agda} であり、層化された版は下の `wf∙`{.Agda} フィールドではじめて作られる。`Lift`{.Agda} が二つの宇宙引数をもつことに注意してほしい。ソースはゼロのままで、ターゲットだけが `ℓ-suc ℓ`{.Agda} である。
<!--/-->

```agda
liftAcc : (n : ℕ) → Acc _<_ n → Acc (λ a b → Lift {ℓ-zero} {ℓ-suc ℓ} (a < b)) n
liftAcc n (acc r) = acc (λ m h → liftAcc m (r m (lower h)))

natOrder : SWO♯ {ℓ-zero} ℕ
natOrder = record
  { _<∙_   = λ a b → Lift (a < b)
```

<!--en-->
With the lifted accessibility in hand, `natOrder`{.Agda} is filled in field by field. The relation sends `a`{.Agda} and `b`{.Agda} to `Lift (a < b)`{.Agda}; trichotomy wraps the decided comparison `triOf a b`{.Agda}, defined below, with the sheaf existential constructor `∣_∣♯`{.Agda}; irreflexivity unwraps its hypothesis and applies the library's `¬m<m`{.Agda}; transitivity unwraps both proofs, composes them with the library's `<-trans`{.Agda}, and re-lifts the result; well-foundedness takes `liftAcc n (<-wellfounded n)`{.Agda} at each `n`{.Agda} and converts it with `Sheafified.fromAcc`{.Agda} into sheafified accessibility. No new mathematics about the natural-number order is proved here, only the level adjustment, the passage to the sheafified forms, and the renaming into the bundle's field names.
<!--zh-->
有了抬升后的可及性，`natOrder`{.Agda} 逐字段填入。关系把 `a`{.Agda} 与 `b`{.Agda} 送到 `Lift (a < b)`{.Agda}；三分律用层化存在量化的构造子 `∣_∣♯`{.Agda} 包装下文定义的已判定比较 `triOf a b`{.Agda}；非自反性拆开假设并应用库的 `¬m<m`{.Agda}；传递性拆开两个证明，用库的 `<-trans`{.Agda} 复合，再把结果重新抬升；良基性对每个 `n`{.Agda} 取 `liftAcc n (<-wellfounded n)`{.Agda}，再由 `Sheafified.fromAcc`{.Agda} 转换成层化的可及性。这里没有为自然数序证明任何新数学，只做了等级调整、向层化形式的过渡和向束字段名的改写。
<!--ja-->
持ち上げられた到達可能性が手に入れば、`natOrder`{.Agda} はフィールドごとに埋められる。関係は `a`{.Agda} と `b`{.Agda} を `Lift (a < b)`{.Agda} に送り、三分律は下で定義する判定済みの比較 `triOf a b`{.Agda} を層化存在量化の構成子 `∣_∣♯`{.Agda} で包み、非反射性は仮定をほどいてライブラリの `¬m<m`{.Agda} を適用し、推移性は二つの証明をほどいてライブラリの `<-trans`{.Agda} で合成してから結果を再度持ち上げ、整礎性は各 `n`{.Agda} に対し `liftAcc n (<-wellfounded n)`{.Agda} を取って `Sheafified.fromAcc`{.Agda} で層化された到達可能性に変換する。ここで自然数の順序について新しい数学が証明されるわけではなく、行われるのはレベルの調整、層化された形への移行、そして束のフィールド名への名前の付け替えだけである。
<!--/-->

```agda
  ; tri∙   = λ a b → ∣ triOf a b ∣♯
  ; irr∙   = λ a h → ¬m<m (lower h)
  ; trans∙ = λ a b c h k → lift (<-trans (lower h) (lower k))
  ; wf∙    = λ n → Sheafified.fromAcc (λ a b → Lift (a < b)) ℓ (liftAcc n (<-wellfounded n)) }
  where
```

<!--en-->
The trichotomy field wraps `triOf`, defined in the `where` block, with `∣_∣♯`{.Agda}. The library's decision procedure `a ≟ b`{.Agda} returns a value of the library's own three-way type `NatOrder.Trichotomy a b`{.Agda}, whose constructors `lt`, `eq` and `gt` carry the same three kinds of evidence as the chapter's `Tri`. So `fromNat` maps constructor to constructor: a strictness proof in either direction is lifted, and an equality is passed through unchanged, since equality of natural numbers needs no level adjustment.
<!--zh-->
三歧字段用 `∣_∣♯`{.Agda} 包装 `where` 块中的 `triOf`。库的判定程序 `a ≟ b`{.Agda} 返回库自己的三路类型 `NatOrder.Trichotomy a b`{.Agda} 的值，其构造子 `lt`、`eq`、`gt` 携带与本章 `Tri` 相同的三种证据。于是 `fromNat` 逐构造子映射：任一方向的严格性证明被抬升，而相等性原样通过，因为自然数的相等无需等级调整。
<!--ja-->
三分律のフィールドは、`where` ブロックの `triOf` を `∣_∣♯`{.Agda} で包んだものである。ライブラリの判定手続き `a ≟ b`{.Agda} は、ライブラリ自身の三路型 `NatOrder.Trichotomy a b`{.Agda} の値を返す。その構成子 `lt`、`eq`、`gt` は本章の `Tri` と同じ三種類の証拠を運ぶ。そこで `fromNat` は構成子ごとに写す。どちらの方向の真に小さいことの証明も持ち上げられ、等式はそのまま通る。自然数の等しさにはレベルの調整が要らないからである。
<!--/-->

```agda
  triOf : (a b : ℕ) → Tri (Lift (a < b)) (a ≡ b) (Lift (b < a))
  triOf a b = fromNat (a ≟ b)
    where
    fromNat : NatOrder.Trichotomy a b → Tri (Lift (a < b)) (a ≡ b) (Lift (b < a))
    fromNat (NatOrder.lt h) = lt (lift h)
```

<!--en-->
The three clauses of `fromNat` complete the translation. Reading them together shows why renaming suffices: the library's comparison data and the chapter's are the same shape, differing only in where the two strictness types live. With this field filled, `natOrder` is a fully assembled bundle, and everything from the previous sections applies to it: given decisions of its questions, the search `leastExistsBy`{.Agda} gives every predicate of null propositions on `ℕ` whose witnesses form an inhabited sheaf existential a least witness, again in the sheaf existential.
<!--zh-->
`fromNat` 的三个子句完成翻译。合起来读可见为何改名就足够：库的比较数据与本章的形状相同，差别只在两个严格性类型所在的等级。填上这个字段后，`natOrder` 便是完整组装的束，前面各节的结论对它适用：给定其问题的判定，搜索 `leastExistsBy`{.Agda} 为 `ℕ` 上每个见证构成非空层化存在量化的零化命题值谓词，给出一个同样位于层化存在量化中的最小见证。
<!--ja-->
`fromNat` の三つの節が翻訳を完成させる。合わせて読めば、名前の付け替えだけで足りる理由が分かる。ライブラリの比較データと本章のものは同じ形をしており、違いは二つの真に小さいことを表す型の住むレベルだけである。このフィールドが埋まれば、`natOrder` は完全に組み立てられた束となり、前節までの結果が適用される。問いの判定が与えられれば、探索 `leastExistsBy`{.Agda} は、証人が層化存在量化として非空である `ℕ` 上の零化命題値の述語に対し、同じく層化存在量化の中にある最小の証人を与える。
<!--/-->

```agda
    fromNat (NatOrder.eq h) = eq h
    fromNat (NatOrder.gt h) = gt (lift h)
```

<!--en-->
## Recap

Strict well-orders can now be passed around as a single structure, compared by trichotomy, and searched for least witnesses. `SWO♯`{.Agda} gathers the relation with its four laws, stated with the sheaf existential and sheafified accessibility. `leastExistsBy`{.Agda} finds a least witness inside the sheaf existential from decisions of its questions, `leastExists`{.Agda} supplies the decisions from internal excluded middle, `extractLeast`{.Agda} turns the existential into an element, and `leastOf`{.Agda}, in the module `Least`{.Agda}, extracts an actual one when the carrier is a set and a sheaf, while `leastOfFormula`{.Agda} requires a formula, environment, and reading theorem before model-facing code can use the same search. The natural-number instance `natOrder`{.Agda} shows how a concrete order is assembled into the bundle. Classical reasoning enters only as the decision asked at each descent step of the search; it is free when the questions have small copies, and otherwise its only cost is null resizing, never an external excluded middle. The bundle definition, its laws and the natural-number order use neither.
<!--zh-->
## 小结

现在，严格良序可以作为一个结构整体传递、以三歧作比较，并搜索最小见证。`SWO♯`{.Agda} 把关系连同四条定律收在一起，三分律用层化存在量化陈述，良基性用层化的可及性陈述。`leastExistsBy`{.Agda} 借其问题的判定在层化存在量化之内找到最小见证，`leastExists`{.Agda} 由内部排中律提供这些判定，`extractLeast`{.Agda} 把存在量化变成元素，而当载体既是集合又是[层]{.term-ref #sheaf}时，模块 `Least`{.Agda} 中的 `leastOf`{.Agda} 提取出真正的最小见证；`leastOfFormula`{.Agda} 则要求公式、环境与读取定理齐备，面向模型的代码才能使用同一套搜索。自然数实例 `natOrder`{.Agda} 展示了一个具体的序如何组装成这个束。经典推理只以搜索每一步下降所问的判定的形式进入；问题有小副本时它是免费的，否则它唯一的代价是零化命题降级，从不假设外部的排中律。束的定义、其定律与自然数序本身两者都不涉及。
<!--ja-->
## まとめ

これで狭義整列順序を一つの構造として受け渡し、三分律で比較し、最小の証人を探索できるようになった。`SWO♯`{.Agda} は関係と四つの法則をまとめ、三分律は層化存在量化で、整礎性は層化された到達可能性で述べる。`leastExistsBy`{.Agda} は問いの判定から層化存在量化の内部で最小の証人を見つけ、`leastExists`{.Agda} は内部排中律から判定を与え、`extractLeast`{.Agda} は存在量化を要素に変え、台が集合かつ層のとき、モジュール `Least`{.Agda} の `leastOf`{.Agda} が実際の最小の証人を取り出す。`leastOfFormula`{.Agda} は論理式、環境、読み取り定理を要求してから、モデルに面するコードに同じ探索を許す。自然数の実例 `natOrder`{.Agda} は、具体的な順序をこの束に組み立てる方法を示す。古典的な推論が入るのは探索の各降下段階で問われる判定としてだけである。問いが小さな複製をもてばそれは無償であり、そうでなければ代価は零化命題リサイズだけで、外部の排中律は仮定されない。束の定義、その法則、そして自然数の順序は、どちらにも触れない。
<!--/-->
