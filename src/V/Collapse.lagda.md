```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The Mostowski collapse
<!--zh-->
# Mostowski 塌缩
<!--ja-->
# Mostowski 崩壊
<!--/-->

```agda
open import Base.Prelude hiding ( iso )
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter constructs the Mostowski collapse inside the cumulative hierarchy. For a set of `V♯`{.Agda}, the map `π`{.Agda}, defined by recursion on membership, sends each set to the set of the collapses of its members that lie in the given set; its range `πX`{.Agda} is a transitive set, and when the given set is extensional `π`{.Agda} is injective and reflects membership, which gives an [isomorphism of structures]{.term-intro #structure-isomorphism} between the given set with its inherited membership and its range. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章在累积层级内部构造 Mostowski 塌缩。对 `V♯`{.Agda} 中的一个集合，沿成员关系递归地定义映射 `π`{.Agda}，它把每个集合送到由其中属于给定集合的那些元素的塌缩所构成的集合；它的值域 `πX`{.Agda} 是传递集，而当给定集合满足外延性时，`π`{.Agda} 是单射并且反映成员关系，从而给出带继承成员关系的给定集合与它的值域之间的[结构同构]{.term-intro #structure-isomorphism}。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は累積階層の内部で Mostowski 崩壊を構成する。`V♯`{.Agda} の集合に対して、帰属関係に沿った再帰で写像 `π`{.Agda} を定義し、各集合を、その要素のうち与えられた集合に属するものの崩壊からなる集合に送る。その値域 `πX`{.Agda} は推移的集合であり、与えられた集合が外延的であれば `π`{.Agda} は単射で帰属関係を反映するので、継承された帰属関係をもつ与えられた集合とその値域の間の[構造の同型]{.term-intro #structure-isomorphism}が得られる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Collapse {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; hProp♯≡ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; sep; trunc; _∈_; 𝒮ᵥ; isSheafV♯; extensionalV; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; _∈ₛ_; ∈∈ₛ )
open import V.Constructions {ℓ} Ω♯r using ( _⊆ᵗ_ )
```

<!--en-->
## Transitive and extensional sets

Take a set `X`{.Agda} of the hierarchy and look only at the elements of the hierarchy that belong to `X`{.Agda}, with the membership inherited from the hierarchy. When is this restricted structure, up to isomorphism, a set in its own right with its true membership? The Mostowski collapse answers by assigning to each element of `X`{.Agda} the set of the collapses of its members that lie in `X`{.Agda}. Two properties of sets govern the result. The range of the collapse is transitive, because a member of a collapse is again a collapse. And the collapse identifies only elements of `X`{.Agda} that have the same members in `X`{.Agda}, so it can be injective only when `X`{.Agda} distinguishes its elements by such members. We state both properties first.

Membership proofs of the hierarchy are viewed through the truth values of null propositions. The notation `x ∈ᵗ y`{.Agda} is the underlying type of the null proposition `x ∈ y`{.Agda}, and `Transitive`{.Agda} says that a class contains every member of each of its elements.
<!--zh-->
## 传递集与外延集

取[层级]{.term-ref #hierarchy}的一个集合 `X`{.Agda}，只考察[层级]{.term-ref #hierarchy}中属于 `X`{.Agda} 的元素，并沿用[层级]{.term-ref #hierarchy}自身的成员关系。这个受限的结构在什么意义上 (相差一个同构) 本身就是一个带真正成员关系的集合？Mostowski 塌缩给出回答：给 `X`{.Agda} 的每个元素指派一个集合，它由该元素中属于 `X`{.Agda} 的那些元素的塌缩构成。结果由集合的两条性质支配。塌缩的值域是传递的，因为塌缩的元素仍是塌缩。而且塌缩只会等同在 `X`{.Agda} 中具有相同元素的 `X`{.Agda} 的元素，所以只有当 `X`{.Agda} 能用这样的元素区分它的各个元素时，塌缩才可能是单射。我们先陈述这两条性质。

[层级]{.term-ref #hierarchy}的成员关系证明通过零化命题的真值来看待。记号 `x ∈ᵗ y`{.Agda} 是零化命题 `x ∈ y`{.Agda} 的底层类型，而 `Transitive`{.Agda} 说一个类包含其每个元素的所有元素。
<!--ja-->
## 推移的集合と外延的集合

[階層]{.term-ref #hierarchy}の集合 `X`{.Agda} を取り、[階層]{.term-ref #hierarchy}の要素のうち `X`{.Agda} に属するものだけを、階層から継承した帰属関係とともに考える。この制限された構造は、同型を除いて、真の帰属関係をもつひとつの集合であると言えるのは、どのようなときであろうか。Mostowski 崩壊は、`X`{.Agda} の各要素に、その要素のうち `X`{.Agda} に属するものの崩壊がなす集合を対応させることで答える。結果は集合の二つの性質に支配される。崩壊の値域は推移的である。崩壊の要素がまた崩壊だからである。また崩壊は、`X`{.Agda} の中で同じ要素をもつ `X`{.Agda} の要素しか同一視しないので、`X`{.Agda} がそのような要素で各要素を区別できるときにのみ単射になりうる。まずこの二つの性質を述べる。

[階層]{.term-ref #hierarchy}の帰属の証明は、零化命題の真理値を通して見る。記法 `x ∈ᵗ y`{.Agda} は零化命題 `x ∈ y`{.Agda} の基礎型であり、`Transitive`{.Agda} は、クラスがその各要素のすべての要素を含むことを述べる。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

<!--en-->
In this chapter `S`{.Agda} abbreviates the carrier `V♯`{.Agda}.

**Definition** (`isTrans`{.Agda}) A set `u`{.Agda} is transitive when its class of members is: if `y`{.Agda} belongs to `x`{.Agda} and `x`{.Agda} belongs to `u`{.Agda}, then `y`{.Agda} belongs to `u`{.Agda}. The class takes values in propositions of level `ℓ-suc ℓ`{.Agda}, and the definition lives in `Type (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
在本章中，`S`{.Agda} 简记载体 `V♯`{.Agda}。

**定义** (`isTrans`{.Agda}) 集合 `u`{.Agda} 是传递的，当它的元素所成的类是传递的：若 `y`{.Agda} 属于 `x`{.Agda} 且 `x`{.Agda} 属于 `u`{.Agda}，则 `y`{.Agda} 属于 `u`{.Agda}。这个类取值于等级 `ℓ-suc ℓ`{.Agda} 的命题，这个定义位于 `Type (ℓ-suc ℓ)`{.Agda}。
<!--ja-->
本章では `S`{.Agda} を台 `V♯`{.Agda} の略記とする。

**定義** (`isTrans`{.Agda}) 集合 `u`{.Agda} が推移的であるとは、その要素のなすクラスが推移的であることをいう。`y`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} が `u`{.Agda} に属するなら、`y`{.Agda} は `u`{.Agda} に属する。このクラスはレベル `ℓ-suc ℓ`{.Agda} の命題に値をとり、定義は `Type (ℓ-suc ℓ)`{.Agda} にある。
<!--/-->

```agda
private
  S : Type (ℓ-suc ℓ)
  S = V♯

isTrans : S → Type (ℓ-suc ℓ)
isTrans u = Transitive (λ x → (x ∈ u) .fst)
```

<!--en-->
**Definition** (`isExt`{.Agda}) A set `X`{.Agda} is extensional when two of its elements `x`{.Agda} and `y`{.Agda} are equal as soon as they have the same members in `X`{.Agda}: if every `z`{.Agda} in `X`{.Agda} that belongs to `x`{.Agda} belongs to `y`{.Agda}, and conversely, then `x ≡ y`{.Agda}. Only members of `X`{.Agda} are compared, so this is the extensionality of the restricted structure on `X`{.Agda}. The extensionality of the hierarchy itself (`extensionalV`{.Agda}) needs no hypothesis. The conclusion is a path, and the hypotheses are two implications between membership types.
<!--zh-->
**定义** (`isExt`{.Agda}) 集合 `X`{.Agda} 是外延的，当它的两个元素 `x`{.Agda} 与 `y`{.Agda} 只要在 `X`{.Agda} 中具有相同的元素就相等：若属于 `x`{.Agda} 的每个 `X`{.Agda} 中的 `z`{.Agda} 都属于 `y`{.Agda}，反之亦然，则 `x ≡ y`{.Agda}。这里只比较 `X`{.Agda} 的元素，所以这是 `X`{.Agda} 上受限结构的外延性。[层级]{.term-ref #hierarchy}自身的外延性 (`extensionalV`{.Agda}) 不需要任何假设。结论是路径，假设是成员关系类型之间的两个蕴涵。
<!--ja-->
**定義** (`isExt`{.Agda}) 集合 `X`{.Agda} が外延的であるとは、その二つの要素 `x`{.Agda} と `y`{.Agda} が、`X`{.Agda} の中で同じ要素をもつなら等しいことをいう。`x`{.Agda} に属する `X`{.Agda} の各 `z`{.Agda} が `y`{.Agda} に属し、逆も成り立つなら、`x ≡ y`{.Agda} である。比べるのは `X`{.Agda} の要素だけなので、これは `X`{.Agda} 上の制限された構造の外延性である。[階層]{.term-ref #hierarchy}自身の外延性 (`extensionalV`{.Agda}) は仮定を要しない。結論はパスであり、仮定は帰属の型の間の二つの含意である。
<!--/-->

```agda
isExt : S → Type (ℓ-suc ℓ)
isExt X = (x y : S) → x ∈ᵗ X → y ∈ᵗ X
        → ((z : S) → z ∈ᵗ X → z ∈ᵗ x → z ∈ᵗ y)
        → ((z : S) → z ∈ᵗ X → z ∈ᵗ y → z ∈ᵗ x)
        → x ≡ y
```

<!--en-->
## The collapsing map

The collapse is built once, for an arbitrary set `X`{.Agda}, and the module `Collapse`{.Agda} fixes `X`{.Agda} for everything that follows. For a set `x`{.Agda}, the value `π x`{.Agda} should be the set of the values `π y`{.Agda} at those members `y`{.Agda} of `x`{.Agda} that also lie in `X`{.Agda}. This is a definition by recursion on membership: to know `π x`{.Agda}, we need `π y`{.Agda} only for members `y`{.Agda} of `x`{.Agda}. The well-foundedness of membership in the hierarchy licenses exactly this form of definition and also supplies its recursion equation. Nothing about `X`{.Agda} is assumed until the section on injectivity.
<!--zh-->
## 塌缩映射

塌缩对任意集合 `X`{.Agda} 一次性构造，模块 `Collapse`{.Agda} 为其后的一切固定 `X`{.Agda}。对集合 `x`{.Agda}，值 `π x`{.Agda} 应当是由 `x`{.Agda} 中同时属于 `X`{.Agda} 的那些元素 `y`{.Agda} 处的值 `π y`{.Agda} 构成的集合。这是沿成员关系的递归定义：要知道 `π x`{.Agda}，只需要 `x`{.Agda} 的元素 `y`{.Agda} 的 `π y`{.Agda}。[层级]{.term-ref #hierarchy}中成员关系的良基性恰好允许这种形式的定义，并同时给出递归等式。在讨论单射性的一节之前，不对 `X`{.Agda} 作任何假设。
<!--ja-->
## 崩壊写像

崩壊は任意の集合 `X`{.Agda} に対して一度だけ構成され、モジュール `Collapse`{.Agda} が以下のすべてについて `X`{.Agda} を固定する。集合 `x`{.Agda} に対し、値 `π x`{.Agda} は、`x`{.Agda} の要素 `y`{.Agda} のうち `X`{.Agda} にも属するものでの値 `π y`{.Agda} がなす集合であるべきである。これは帰属に関する再帰による定義である。`π x`{.Agda} を知るには、`x`{.Agda} の要素 `y`{.Agda} についての `π y`{.Agda} が分かれば足りる。[階層]{.term-ref #hierarchy}における帰属の整礎性が、まさにこの形の定義を可能にし、再帰の等式も与えてくれる。単射性の節に入るまで、`X`{.Agda} についての仮定は置かない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Collapse (X : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Fiber`{.Agda}) The members of `x`{.Agda} that lie in `X`{.Agda} need an index type. The canonical presentation `⟪ x ⟫`{.Agda} of `x`{.Agda} is a small type, provided by Ω♯-resizing, and `⟪ x ⟫↪`{.Agda} names with each index an element of the hierarchy. The type `Fiber x`{.Agda} collects the indices `m`{.Agda} whose named element `⟪ x ⟫↪ m`{.Agda} belongs to `X`{.Agda} in the small form `_∈ₛ_`{.Agda} of membership. That form is a proposition at level `ℓ`{.Agda}, so `Fiber x`{.Agda} lies in `Type ℓ`{.Agda} and the set it presents is a legitimate set of `V♯`{.Agda}.
<!--zh-->
**定义** (`Fiber`{.Agda}) `x`{.Agda} 中属于 `X`{.Agda} 的那些元素需要一个索引类型。`x`{.Agda} 的典范呈现 `⟪ x ⟫`{.Agda} 是由 Ω♯ 降级提供的小类型，而 `⟪ x ⟫↪`{.Agda} 为每个索引命名[层级]{.term-ref #hierarchy}的一个元素。类型 `Fiber x`{.Agda} 收集这样的索引 `m`{.Agda}：它所命名的元素 `⟪ x ⟫↪ m`{.Agda} 按成员关系的小形式 `_∈ₛ_`{.Agda} 属于 `X`{.Agda}。该形式是等级 `ℓ`{.Agda} 的命题，所以 `Fiber x`{.Agda} 位于 `Type ℓ`{.Agda}，由它呈现的集合是 `V♯`{.Agda} 中合法的集合。
<!--ja-->
**定義** (`Fiber`{.Agda}) `x`{.Agda} の要素のうち `X`{.Agda} に属するものには、添字の型が要る。`x`{.Agda} の正準な提示 `⟪ x ⟫`{.Agda} は Ω♯ リサイズが与える小さな型であり、`⟪ x ⟫↪`{.Agda} が各添字に[階層]{.term-ref #hierarchy}の要素を名指す。型 `Fiber x`{.Agda} は、名指される要素 `⟪ x ⟫↪ m`{.Agda} が帰属の小さな形 `_∈ₛ_`{.Agda} で `X`{.Agda} に属するような添字 `m`{.Agda} を集める。この形はレベル `ℓ`{.Agda} の命題なので、`Fiber x`{.Agda} は `Type ℓ`{.Agda} にあり、それが提示する集合は `V♯`{.Agda} の正当な集合である。
<!--/-->

```agda
  Fiber : S → Type ℓ
  Fiber x = Σ[ m ∶ ⟪ x ⟫ ] ⟨ ⟪ x ⟫↪ m ∈ₛ X ⟩
```

<!--en-->
**Definition** (`step`{.Agda}) Suppose `rec`{.Agda} assigns a set to every member of `x`{.Agda}. Then `step x rec`{.Agda} is the set presented by `Fiber x`{.Agda} whose value at an index `p`{.Agda} is `rec`{.Agda} at the named member `⟪ x ⟫↪ (p .fst)`{.Agda}. The function `rec`{.Agda} takes a set together with a proof that it is a member of `x`{.Agda}, and `member x (p .fst)`{.Agda} supplies this proof for the named element.
<!--zh-->
**定义** (`step`{.Agda}) 设 `rec`{.Agda} 给 `x`{.Agda} 的每个元素指派一个集合。则 `step x rec`{.Agda} 是由 `Fiber x`{.Agda} 呈现的集合，它在索引 `p`{.Agda} 处的值是 `rec`{.Agda} 在所命名元素 `⟪ x ⟫↪ (p .fst)`{.Agda} 处的值。函数 `rec`{.Agda} 接收一个集合，以及它是 `x`{.Agda} 的元素的证明，对所命名的元素，这个证明由 `member x (p .fst)`{.Agda} 提供。
<!--ja-->
**定義** (`step`{.Agda}) `rec`{.Agda} が `x`{.Agda} の各要素に集合を割り当てるとする。このとき `step x rec`{.Agda} は `Fiber x`{.Agda} が提示する集合で、添字 `p`{.Agda} での値は、名指される要素 `⟪ x ⟫↪ (p .fst)`{.Agda} での `rec`{.Agda} の値である。関数 `rec`{.Agda} は集合と、それが `x`{.Agda} の要素であることの証明を受け取り、名指される要素についてのこの証明は `member x (p .fst)`{.Agda} が与える。
<!--/-->

```agda
  step : (x : S) → (∀ y → y ∈ᵗ x → S) → S
  step x rec = sett (Fiber x) (λ p → rec (⟪ x ⟫↪ (p .fst)) (member x (p .fst)))
```

<!--en-->
**Construction** (`π`{.Agda}) The recursion principle `∈-rec`{.Agda}, applied to `step`{.Agda}, defines the collapse. It needs the values to lie in sets that are sheaves: `trunc`{.Agda} makes `V♯`{.Agda} a set and `isSheafV♯`{.Agda} makes it a sheaf. The definition is `opaque`{.Agda}, so that proof terms which mention `π`{.Agda} do not unfold it.
<!--zh-->
**构造** (`π`{.Agda}) 把递归原理 `∈-rec`{.Agda} 应用于 `step`{.Agda}，就定义了塌缩。它要求取值落在作为层的集合中：`trunc`{.Agda} 使 `V♯`{.Agda} 成为集合，`isSheafV♯`{.Agda} 使它成为[层]{.term-ref #sheaf}。这个定义是 `opaque`{.Agda} 的，所以提到 `π`{.Agda} 的证明项不会展开它。
<!--ja-->
**構成** (`π`{.Agda}) 再帰の原理 `∈-rec`{.Agda} を `step`{.Agda} に適用すると、崩壊が定義される。値が層となる集合に入ることが求められ、`trunc`{.Agda} が `V♯`{.Agda} を集合にし、`isSheafV♯`{.Agda} が[層]{.term-ref #sheaf}にする。定義は `opaque`{.Agda} なので、`π`{.Agda} に言及する証明項はこれを展開しない。
<!--/-->

```agda
  opaque
    π : S → S
    π = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) step
```

<!--en-->
**Lemma** (`π-compute`{.Agda}) The recursion equation `π x ≡ step x (λ y _ → π y)`{.Agda} unfolds `π x`{.Agda} into the set presented by `step x`{.Agda} with the recursive calls in place. It is the companion `∈-rec-eq`{.Agda} of the recursion principle. The block `unfolding π`{.Agda} lets this one proof see through the sealed definition, and every later argument rewrites membership in `π x`{.Agda} along this equation.
<!--zh-->
**引理** (`π-compute`{.Agda}) 递归等式 `π x ≡ step x (λ y _ → π y)`{.Agda} 把 `π x`{.Agda} 展开为 `step x`{.Agda} 所呈现的集合，其中递归调用都已就位。它是递归原理的伴随结论 `∈-rec-eq`{.Agda}。块 `unfolding π`{.Agda} 让这一条证明看透被密封的定义，其后的每个论证都沿这条等式改写 `π x`{.Agda} 的成员关系。
<!--ja-->
**補題** (`π-compute`{.Agda}) 再帰の等式 `π x ≡ step x (λ y _ → π y)`{.Agda} は、`π x`{.Agda} を、再帰呼び出しを置いた `step x`{.Agda} が提示する集合へ展開する。これは再帰の原理に付随する `∈-rec-eq`{.Agda} である。ブロック `unfolding π`{.Agda} は、この証明だけに封印された定義の中を見せ、以後のすべての議論は、この等式に沿って `π x`{.Agda} への帰属を書き換える。
<!--/-->

```agda
  opaque
    unfolding π
    π-compute : (x : S) → π x ≡ step x (λ y _ → π y)
    π-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) step
```

<!--en-->
## The range of the collapse

Which sets belong to `π x`{.Agda}? By the recursion equation, `π x`{.Agda} is presented by `Fiber x`{.Agda}, so its members are the values `π y`{.Agda} at the members `y`{.Agda} of `x`{.Agda} that lie in `X`{.Agda}. Membership in a presented set is a sheaf existential of an index, so the statement ends with a sheaf existential.

**Lemma** (`π-member`{.Agda}) If `z`{.Agda} belongs to `π x`{.Agda}, then, in the sense of the sheaf existential, `z`{.Agda} is the collapse of some element of `X`{.Agda}. Rewriting the hypothesis along `π-compute x`{.Agda} gives the membership in a presented set, which is a sheaf existential of an index pair together with a path `π (⟪ x ⟫↪ (p .fst)) ≡ z`{.Agda}. We transform this witness with `map♯`{.Agda}.
<!--zh-->
## 塌缩的值域

哪些集合属于 `π x`{.Agda}？由递归等式，`π x`{.Agda} 由 `Fiber x`{.Agda} 呈现，所以它的元素就是 `x`{.Agda} 中属于 `X`{.Agda} 的那些元素 `y`{.Agda} 处的值 `π y`{.Agda}。属于一个呈现集合就是索引的层化存在量化，所以陈述以层化存在量化结尾。

**引理** (`π-member`{.Agda}) 若 `z`{.Agda} 属于 `π x`{.Agda}，则在层化存在量化的意义下，`z`{.Agda} 是 `X`{.Agda} 的某个元素的塌缩。沿 `π-compute x`{.Agda} 改写假设，得到属于一个呈现集合的陈述，它是索引对 `p`{.Agda} 以及路径 `π (⟪ x ⟫↪ (p .fst)) ≡ z`{.Agda} 的层化存在量化。我们用 `map♯`{.Agda} 变换这个见证。
<!--ja-->
## 崩壊の値域

どの集合が `π x`{.Agda} に属するのか。再帰の等式により、`π x`{.Agda} は `Fiber x`{.Agda} が提示するので、その要素は、`x`{.Agda} の要素 `y`{.Agda} のうち `X`{.Agda} に属するものでの値 `π y`{.Agda} である。提示された集合への帰属は添字の層化存在量化なので、主張は層化存在量化で終わる。

**補題** (`π-member`{.Agda}) `z`{.Agda} が `π x`{.Agda} に属するなら、層化存在量化の意味で、`z`{.Agda} は `X`{.Agda} のある要素の崩壊である。仮定を `π-compute x`{.Agda} に沿って書き換えると、提示された集合への帰属が得られ、それは添字の組 `p`{.Agda} とパス `π (⟪ x ⟫↪ (p .fst)) ≡ z`{.Agda} の層化存在量化である。この証人を `map♯`{.Agda} で変換する。
<!--/-->

```agda
  π-member : (x z : S) → z ∈ᵗ π x → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z)) ∥♯[ ℓ ]
  π-member x z z∈ = map♯ mk (subst (z ∈ᵗ_) (π-compute x) z∈)
```

<!--en-->
The function `mk`{.Agda} repackages the index pair. The witness is the named member `⟪ x ⟫↪ (u .fst .fst)`{.Agda}. It lies in `X`{.Agda} because the second component of `∈∈ₛ`{.Agda} converts the small membership of the index pair into membership. The path is reused unchanged.
<!--zh-->
函数 `mk`{.Agda} 重新包装索引对。见证是所命名的元素 `⟪ x ⟫↪ (u .fst .fst)`{.Agda}。它属于 `X`{.Agda}，因为 `∈∈ₛ`{.Agda} 的第二分量把索引对的小成员关系转换为成员关系。路径原样沿用。
<!--ja-->
関数 `mk`{.Agda} は添字の組を詰め直す。証人は名指される要素 `⟪ x ⟫↪ (u .fst .fst)`{.Agda} である。それが `X`{.Agda} に属するのは、`∈∈ₛ`{.Agda} の第二成分が、添字の組の小さな帰属を帰属に変換するからである。パスはそのまま使う。
<!--/-->

```agda
    where
    mk : Σ[ p ∶ Fiber x ] (π (⟪ x ⟫↪ (p .fst)) ≡ z) → Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z))
    mk u = ⟪ x ⟫↪ (u .fst .fst) , ∈∈ₛ {a = ⟪ x ⟫↪ (u .fst .fst)} {b = X} .snd (u .fst .snd) , u .snd
```

<!--en-->
**Definition** (`πX`{.Agda}) The range of the collapse on the carrier is presented by the index type of `X`{.Agda} itself. The set `πX`{.Agda} has the values `π (⟪ X ⟫↪ m)`{.Agda}, one for each index `m`{.Agda}, so its members are the collapses of the elements of `X`{.Agda}.
<!--zh-->
**定义** (`πX`{.Agda}) 塌缩在载体上的值域由 `X`{.Agda} 自己的索引类型呈现。集合 `πX`{.Agda} 对每个索引 `m`{.Agda} 有一个值 `π (⟪ X ⟫↪ m)`{.Agda}，所以它的元素就是 `X`{.Agda} 的元素的塌缩。
<!--ja-->
**定義** (`πX`{.Agda}) 台の上での崩壊の値域は、`X`{.Agda} 自身の添字の型で提示される。集合 `πX`{.Agda} は各添字 `m`{.Agda} に対して値 `π (⟪ X ⟫↪ m)`{.Agda} をもつので、その要素は `X`{.Agda} の要素の崩壊である。
<!--/-->

```agda
  πX : S
  πX = sett ⟪ X ⟫ (λ m → π (⟪ X ⟫↪ m))
```

<!--en-->
**Lemma** (`πX-member`{.Agda}) Every member of `πX`{.Agda} is, in the sense of the sheaf existential, the collapse of an element of `X`{.Agda}. An index `u`{.Agda} gives the element `⟪ X ⟫↪ (u .fst)`{.Agda}, and `member X (u .fst)`{.Agda} proves that it belongs to `X`{.Agda}.
<!--zh-->
**引理** (`πX-member`{.Agda}) `πX`{.Agda} 的每个元素在层化存在量化的意义下，都是 `X`{.Agda} 的某个元素的塌缩。索引 `u`{.Agda} 给出元素 `⟪ X ⟫↪ (u .fst)`{.Agda}，而 `member X (u .fst)`{.Agda} 证明它属于 `X`{.Agda}。
<!--ja-->
**補題** (`πX-member`{.Agda}) `πX`{.Agda} のどの要素も、層化存在量化の意味で、`X`{.Agda} のある要素の崩壊である。添字 `u`{.Agda} が要素 `⟪ X ⟫↪ (u .fst)`{.Agda} を与え、`member X (u .fst)`{.Agda} がそれが `X`{.Agda} に属することを証明する。
<!--/-->

```agda
  πX-member : (z : S) → z ∈ᵗ πX → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (π y ≡ z)) ∥♯[ ℓ ]
  πX-member z = map♯ λ u → ⟪ X ⟫↪ (u .fst) , member X (u .fst) , u .snd
```

<!--en-->
**Lemma** (`πX-intro`{.Agda}) Conversely, if `y`{.Agda} belongs to `X`{.Agda}, then `π y`{.Agda} belongs to `πX`{.Agda}. A proof `y∈X`{.Agda} gives an actual index `m`{.Agda} with `⟪ X ⟫↪ m ≡ y`{.Agda} by `∈-asFiber`{.Agda}, without eliminating a sheaf existential: the presentation is equivalent to the type of members, and the inverse of that equivalence reads the index off the pair of `y`{.Agda} and its proof. Applying `cong π`{.Agda} to that path shows that `π y`{.Agda} is the value at the index `m`{.Agda}, and `∣_∣♯`{.Agda} injects this witness.
<!--zh-->
**引理** (`πX-intro`{.Agda}) 反过来，若 `y`{.Agda} 属于 `X`{.Agda}，则 `π y`{.Agda} 属于 `πX`{.Agda}。证明 `y∈X`{.Agda} 由 `∈-asFiber`{.Agda} 给出实际的索引 `m`{.Agda}，使 `⟪ X ⟫↪ m ≡ y`{.Agda}，无需消去层化存在量化：呈现等价于元素的类型，该等价的逆从 `y`{.Agda} 及其证明所成的对中读出索引。对这条路径应用 `cong π`{.Agda}，说明 `π y`{.Agda} 是索引 `m`{.Agda} 处的值，再由 `∣_∣♯`{.Agda} 注入这个见证。
<!--ja-->
**補題** (`πX-intro`{.Agda}) 逆に、`y`{.Agda} が `X`{.Agda} に属するなら、`π y`{.Agda} は `πX`{.Agda} に属する。証明 `y∈X`{.Agda} から `∈-asFiber`{.Agda} が、層化存在量化を除去することなく、実際の添字 `m`{.Agda} と `⟪ X ⟫↪ m ≡ y`{.Agda} を与える。提示は要素の型と同値であり、その同値の逆が、`y`{.Agda} とその証明の対から添字を読み取るからである。このパスに `cong π`{.Agda} を適用すれば `π y`{.Agda} が添字 `m`{.Agda} での値であることが分かり、この証人を `∣_∣♯`{.Agda} で注入する。
<!--/-->

```agda
  πX-intro : (y : S) → y ∈ᵗ X → π y ∈ᵗ πX
  πX-intro y y∈X = ∣ ∈-asFiber y∈X .fst , cong π (∈-asFiber y∈X .snd) ∣♯
```

<!--en-->
**Lemma** (`πX-trans`{.Agda}) The range is transitive: if `y`{.Agda} belongs to `x`{.Agda} and `x`{.Agda} belongs to `πX`{.Agda}, then `y`{.Agda} belongs to `πX`{.Agda}. By `πX-member`{.Agda}, `x`{.Agda} is the collapse of some element of `X`{.Agda}, in the sense of the sheaf existential. The goal `y ∈ πX`{.Agda} is a null proposition, so `rec♯`{.Agda} eliminates this sheaf existential and we may assume an actual witness.
<!--zh-->
**引理** (`πX-trans`{.Agda}) 值域是传递的：若 `y`{.Agda} 属于 `x`{.Agda} 且 `x`{.Agda} 属于 `πX`{.Agda}，则 `y`{.Agda} 属于 `πX`{.Agda}。由 `πX-member`{.Agda}，在层化存在量化的意义下，`x`{.Agda} 是 `X`{.Agda} 的某个元素的塌缩。目标 `y ∈ πX`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 可以消去这个层化存在量化，使我们可以假定有实际的见证。
<!--ja-->
**補題** (`πX-trans`{.Agda}) 値域は推移的である。`y`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} が `πX`{.Agda} に属するなら、`y`{.Agda} は `πX`{.Agda} に属する。`πX-member`{.Agda} により、層化存在量化の意味で、`x`{.Agda} は `X`{.Agda} のある要素の崩壊である。ゴール `y ∈ πX`{.Agda} は零化命題なので、`rec♯`{.Agda} がこの層化存在量化を除去し、実際の証人があると仮定してよい。
<!--/-->

```agda
  πX-trans : isTrans πX
  πX-trans {x} {y} y∈x x∈πX =
    rec♯ ((y ∈ πX) .fst) ((y ∈ πX) .snd) go (πX-member x x∈πX)
    where
```

<!--en-->
Let the witness be `z`{.Agda} in `X`{.Agda} with `π z ≡ x`{.Agda}. Transporting `y ∈ x`{.Agda} along this path gives `y ∈ π z`{.Agda}, and `π-member`{.Agda} then shows that `y`{.Agda} is itself, in the sense of the sheaf existential, the collapse of some element of `X`{.Agda}. The goal is still null, so `rec♯`{.Agda} eliminates once more.
<!--zh-->
设见证为 `X`{.Agda} 中的 `z`{.Agda}，使 `π z ≡ x`{.Agda}。沿这条路径传输 `y ∈ x`{.Agda}，得到 `y ∈ π z`{.Agda}，于是 `π-member`{.Agda} 说明，在层化存在量化的意义下，`y`{.Agda} 本身也是 `X`{.Agda} 的某个元素的塌缩。目标仍是零化命题，所以 `rec♯`{.Agda} 再消去一次。
<!--ja-->
証人を、`X`{.Agda} の `z`{.Agda} で `π z ≡ x`{.Agda} を満たすものとする。このパスに沿って `y ∈ x`{.Agda} を輸送すると `y ∈ π z`{.Agda} が得られ、`π-member`{.Agda} により、層化存在量化の意味で `y`{.Agda} 自身も `X`{.Agda} のある要素の崩壊である。ゴールはなお零化命題なので、`rec♯`{.Agda} がもう一度除去する。
<!--/-->

```agda
    go : Σ[ z ∶ S ] ((z ∈ᵗ X) × (π z ≡ x)) → y ∈ᵗ πX
    go u = rec♯ ((y ∈ πX) .fst) ((y ∈ πX) .snd) go₂
             (π-member (u .fst) y (subst (y ∈ᵗ_) (sym (u .snd .snd)) y∈x))
```

<!--en-->
For such an element `w`{.Agda} of `X`{.Agda} with `π w ≡ y`{.Agda}, `πX-intro`{.Agda} gives `π w ∈ πX`{.Agda}, and transport along the path gives `y ∈ πX`{.Agda}. Thus `πX`{.Agda} is a transitive set. No induction on `y`{.Agda} is needed, because membership in a presented set already exposes the collapse data.
<!--zh-->
对 `X`{.Agda} 的这样一个元素 `w`{.Agda}，使 `π w ≡ y`{.Agda}，`πX-intro`{.Agda} 给出 `π w ∈ πX`{.Agda}，沿路径传输得到 `y ∈ πX`{.Agda}。因此 `πX`{.Agda} 是传递集。这里不需要对 `y`{.Agda} 归纳，因为属于一个呈现集合已经直接给出塌缩的数据。
<!--ja-->
`X`{.Agda} のこのような要素 `w`{.Agda} で `π w ≡ y`{.Agda} となるものについて、`πX-intro`{.Agda} が `π w ∈ πX`{.Agda} を与え、パスに沿った輸送が `y ∈ πX`{.Agda} を与える。したがって `πX`{.Agda} は推移的集合である。提示された集合への帰属が崩壊のデータをそのまま与えるので、`y`{.Agda} についての帰納法は要らない。
<!--/-->

```agda
      where
      go₂ : Σ[ w ∶ S ] ((w ∈ᵗ X) × (π w ≡ y)) → y ∈ᵗ πX
      go₂ w = subst (_∈ᵗ πX) (w .snd .snd) (πX-intro (w .fst) (w .snd .fst))
```

<!--en-->
## Membership between collapses

The range is a transitive set, but the collapse should also relate membership in `X`{.Agda} to membership between the collapses. The forward direction needs no hypothesis on `X`{.Agda}.

**Lemma** (`π∈-fwd`{.Agda}) If `y`{.Agda} belongs to `x`{.Agda} and `y`{.Agda} belongs to `X`{.Agda}, then `π y`{.Agda} belongs to `π x`{.Agda}. By the recursion equation, it suffices to place `π y`{.Agda} in the set presented by `step x`{.Agda}.
<!--zh-->
## 塌缩之间的成员关系

值域是传递集，但塌缩还应当把 `X`{.Agda} 中的成员关系与塌缩之间的成员关系联系起来。正向不需要对 `X`{.Agda} 的任何假设。

**引理** (`π∈-fwd`{.Agda}) 若 `y`{.Agda} 属于 `x`{.Agda} 且 `y`{.Agda} 属于 `X`{.Agda}，则 `π y`{.Agda} 属于 `π x`{.Agda}。由递归等式，只需把 `π y`{.Agda} 放进 `step x`{.Agda} 所呈现的集合中。
<!--ja-->
## 崩壊の間の帰属

値域は推移的集合であるが、崩壊は `X`{.Agda} の中の帰属と崩壊の間の帰属も結びつけるべきである。順方向は `X`{.Agda} についての仮定を要しない。

**補題** (`π∈-fwd`{.Agda}) `y`{.Agda} が `x`{.Agda} に属し、`y`{.Agda} が `X`{.Agda} に属するなら、`π y`{.Agda} は `π x`{.Agda} に属する。再帰の等式により、`step x`{.Agda} が提示する集合に `π y`{.Agda} を入れれば十分である。
<!--/-->

```agda
  π∈-fwd : (x y : S) → y ∈ᵗ x → y ∈ᵗ X → π y ∈ᵗ π x
  π∈-fwd x y yx yu = subst (π y ∈ᵗ_) (sym (π-compute x)) wit
    where
```

<!--en-->
Membership `y ∈ x`{.Agda} is turned into an index: `∈-asFiber`{.Agda} gives an actual index `m`{.Agda} of the presentation of `x`{.Agda} with a path `p`{.Agda} from the named member `⟪ x ⟫↪ m`{.Agda} to `y`{.Agda}.
<!--zh-->
成员关系 `y ∈ x`{.Agda} 被转化为一个索引：`∈-asFiber`{.Agda} 给出 `x`{.Agda} 的呈现的一个实际索引 `m`{.Agda}，以及从所命名元素 `⟪ x ⟫↪ m`{.Agda} 到 `y`{.Agda} 的路径 `p`{.Agda}。
<!--ja-->
帰属 `y ∈ x`{.Agda} は添字に変換される。`∈-asFiber`{.Agda} が、`x`{.Agda} の提示の実際の添字 `m`{.Agda} と、名指される要素 `⟪ x ⟫↪ m`{.Agda} から `y`{.Agda} へのパス `p`{.Agda} を与える。
<!--/-->

```agda
    m : ⟪ x ⟫
    m = ∈-asFiber yx .fst
    p : ⟪ x ⟫↪ m ≡ y
    p = ∈-asFiber yx .snd
```

<!--en-->
The index `m`{.Agda} belongs to `Fiber x`{.Agda} once the named member lies in `X`{.Agda}. The hypothesis `yu`{.Agda} speaks about `y`{.Agda}, so we transport it backwards along `p`{.Agda}, and the forward half of `∈∈ₛ`{.Agda} turns the result into the small membership that `Fiber x`{.Agda} requires. Then `π y`{.Agda} is the value of the presented set at the index `(m , _)`{.Agda}, and `cong π p`{.Agda} is the required path.
<!--zh-->
只要所命名的元素属于 `X`{.Agda}，索引 `m`{.Agda} 就属于 `Fiber x`{.Agda}。假设 `yu`{.Agda} 谈论的是 `y`{.Agda}，所以我们沿 `p`{.Agda} 反向传输它，再由 `∈∈ₛ`{.Agda} 的前向部分把结果化为 `Fiber x`{.Agda} 所要求的小成员关系。于是 `π y`{.Agda} 是呈现集合在索引 `(m , _)`{.Agda} 处的值，`cong π p`{.Agda} 就是所需的路径。
<!--ja-->
名指される要素が `X`{.Agda} に属すれば、添字 `m`{.Agda} は `Fiber x`{.Agda} に属する。仮定 `yu`{.Agda} は `y`{.Agda} についてのものなので、`p`{.Agda} に沿って逆向きに輸送し、`∈∈ₛ`{.Agda} の順方向の半分で結果を `Fiber x`{.Agda} が求める小さな帰属に変える。すると `π y`{.Agda} は提示された集合の添字 `(m , _)`{.Agda} での値であり、`cong π p`{.Agda} が必要なパスである。
<!--/-->

```agda
    wit : π y ∈ᵗ sett (Fiber x) (λ q → π (⟪ x ⟫↪ (q .fst)))
    wit = ∣ (m , ∈∈ₛ {a = ⟪ x ⟫↪ m} {b = X} .fst (subst (_∈ᵗ X) (sym p) yu)) , cong π p ∣♯
```

<!--en-->
**Lemma** (`π∈-recover`{.Agda}) If `π z`{.Agda} belongs to `π x`{.Agda}, and every `b`{.Agda} in `x`{.Agda} and in `X`{.Agda} with the same collapse as `z`{.Agda} equals `z`{.Agda}, then `z`{.Agda} belongs to `x`{.Agda}. For the converse of the forward lemma we want to read `z ∈ x`{.Agda} off `π z ∈ π x`{.Agda}. The hypothesis says that `π z`{.Agda} is the collapse of some member `b`{.Agda} of `x`{.Agda} that lies in `X`{.Agda}, and the comparison `same`{.Agda} identifies this `b`{.Agda} with `z`{.Agda}. The lemma is private to the module.
<!--zh-->
**引理** (`π∈-recover`{.Agda}) 若 `π z`{.Agda} 属于 `π x`{.Agda}，并且每个同时属于 `x`{.Agda} 与 `X`{.Agda}、塌缩与 `z`{.Agda} 相同的 `b`{.Agda} 都等于 `z`{.Agda}，则 `z`{.Agda} 属于 `x`{.Agda}。为了得到正向引理的逆，我们希望从 `π z ∈ π x`{.Agda} 读出 `z ∈ x`{.Agda}。假设说，`π z`{.Agda} 是 `x`{.Agda} 的某个属于 `X`{.Agda} 的元素 `b`{.Agda} 的塌缩，而比较 `same`{.Agda} 把这个 `b`{.Agda} 等同于 `z`{.Agda}。该引理在模块内是私有的。
<!--ja-->
**補題** (`π∈-recover`{.Agda}) `π z`{.Agda} が `π x`{.Agda} に属し、`x`{.Agda} と `X`{.Agda} に属して `z`{.Agda} と同じ崩壊をもつ `b`{.Agda} がすべて `z`{.Agda} に等しいなら、`z`{.Agda} は `x`{.Agda} に属する。順方向の補題の逆を得るために、`π z ∈ π x`{.Agda} から `z ∈ x`{.Agda} を読み取りたい。仮定は、`π z`{.Agda} が `x`{.Agda} のある要素 `b`{.Agda} で `X`{.Agda} に属するものの崩壊であると述べ、比較 `same`{.Agda} がこの `b`{.Agda} を `z`{.Agda} と同一視する。この補題はモジュールの内部に非公開としておく。
<!--/-->

```agda
  private
    π∈-recover : (x z : S) → π z ∈ᵗ π x
               → ((b : S) → b ∈ᵗ x → b ∈ᵗ X → π b ≡ π z → b ≡ z)
               → z ∈ᵗ x
```

<!--en-->
The goal `z ∈ x`{.Agda} is null. Rewriting the hypothesis along `π-compute x`{.Agda} gives the membership in a presented set, so `rec♯`{.Agda} eliminates the sheaf existential into the function `back`{.Agda}.
<!--zh-->
目标 `z ∈ x`{.Agda} 是零化的。沿 `π-compute x`{.Agda} 改写假设，得到属于呈现集合的陈述，所以 `rec♯`{.Agda} 把层化存在量化消去为函数 `back`{.Agda}。
<!--ja-->
ゴール `z ∈ x`{.Agda} は零化的である。仮定を `π-compute x`{.Agda} に沿って書き換えると提示された集合への帰属になるので、`rec♯`{.Agda} が層化存在量化を関数 `back`{.Agda} へ除去する。
<!--/-->

```agda
    π∈-recover x z h same = rec♯ ((z ∈ x) .fst) ((z ∈ x) .snd) back
      (subst (π z ∈ᵗ_) (π-compute x) h)
```

<!--en-->
Given an index pair `u`{.Agda} whose named member `b`{.Agda} satisfies `π b ≡ π z`{.Agda}, the function `back`{.Agda} has to show that `z`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
给定索引对 `u`{.Agda}，其所命名的元素 `b`{.Agda} 满足 `π b ≡ π z`{.Agda}，函数 `back`{.Agda} 要证明 `z`{.Agda} 属于 `x`{.Agda}。
<!--ja-->
名指される要素 `b`{.Agda} が `π b ≡ π z`{.Agda} を満たす添字の組 `u`{.Agda} が与えられたとき、関数 `back`{.Agda} は `z`{.Agda} が `x`{.Agda} に属することを示さなければならない。
<!--/-->

```agda
      where
      back : Σ[ p ∶ Fiber x ] (π (⟪ x ⟫↪ (p .fst)) ≡ π z) → z ∈ᵗ x
```

<!--en-->
The comparison `same`{.Agda} applies to `b`{.Agda}. Its hypotheses are `member x (u .fst .fst)`{.Agda}, which gives `b ∈ x`{.Agda}, and the second half of `∈∈ₛ`{.Agda}, which turns the small membership in the index pair into `b ∈ X`{.Agda}. It returns `b ≡ z`{.Agda}, and transport along it carries the membership `b ∈ x`{.Agda} to `z ∈ x`{.Agda}.
<!--zh-->
比较 `same`{.Agda} 可作用于 `b`{.Agda}。它的假设是：`member x (u .fst .fst)`{.Agda}，给出 `b ∈ x`{.Agda}；以及 `∈∈ₛ`{.Agda} 的后半部分，它把索引对中的小成员关系化为 `b ∈ X`{.Agda}。它返回 `b ≡ z`{.Agda}，沿它传输，把成员关系 `b ∈ x`{.Agda} 带到 `z ∈ x`{.Agda}。
<!--ja-->
比較 `same`{.Agda} が `b`{.Agda} に適用できる。その仮定は、`b ∈ x`{.Agda} を与える `member x (u .fst .fst)`{.Agda} と、添字の組の小さな帰属を `b ∈ X`{.Agda} に変える `∈∈ₛ`{.Agda} の後半である。比較は `b ≡ z`{.Agda} を返し、それに沿った輸送が帰属 `b ∈ x`{.Agda} を `z ∈ x`{.Agda} に運ぶ。
<!--/-->

```agda
      back u = subst (_∈ᵗ x)
        (same (⟪ x ⟫↪ (u .fst .fst)) (member x (u .fst .fst)) (∈∈ₛ {a = ⟪ x ⟫↪ (u .fst .fst)} {b = X} .snd (u .fst .snd)) (u .snd))
        (member x (u .fst .fst))
```

<!--en-->
## Injectivity from extensionality

Now suppose that `X`{.Agda} is extensional. We show that `π`{.Agda} is injective on `X`{.Agda}, by induction on membership, and consequently that it preserves and reflects membership between elements of `X`{.Agda}. The induction predicate `P`{.Agda} at `x`{.Agda} is the injectivity statement itself: every `y`{.Agda} in `X`{.Agda} with the same collapse as `x`{.Agda} equals `x`{.Agda}. Induction along membership eliminates into null propositions, so `P x`{.Agda} must be shown to be null. The module `InjExt`{.Agda} takes the hypothesis `Xext`{.Agda} as a parameter, so that it is available nowhere else.
<!--zh-->
## 由外延性得到单射性

现在设 `X`{.Agda} 是外延的。我们沿成员关系归纳证明 `π`{.Agda} 在 `X`{.Agda} 上单射，并由此得到它保持并反映 `X`{.Agda} 的元素之间的成员关系。`x`{.Agda} 处的归纳谓词 `P`{.Agda} 就是单射性陈述本身：`X`{.Agda} 中与 `x`{.Agda} 塌缩相同的每个 `y`{.Agda} 都等于 `x`{.Agda}。沿成员关系的归纳消去到零化命题中，所以必须证明 `P x`{.Agda} 是零化的。模块 `InjExt`{.Agda} 把假设 `Xext`{.Agda} 取作参数，使它在别处不可用。
<!--ja-->
## 外延性から単射性へ

`X`{.Agda} が外延的であるとする。帰属に関する帰納法で `π`{.Agda} が `X`{.Agda} 上で単射であることを示し、そこから、`X`{.Agda} の要素の間の帰属を保存し反映することを導く。`x`{.Agda} での帰納法の述語 `P`{.Agda} は単射性の主張そのものである。`X`{.Agda} の `y`{.Agda} で崩壊が `x`{.Agda} と同じものは、すべて `x`{.Agda} に等しい。帰属に沿った帰納法は零化命題へ除去するので、`P x`{.Agda} が零化的であることを示さなければならない。モジュール `InjExt`{.Agda} は仮定 `Xext`{.Agda} を引数にとり、他の場所ではこれが使えないようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module InjExt (Xext : isExt X) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`P`{.Agda}) The injectivity statement at `x`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda}: a path between two sets of `V♯`{.Agda} is a proposition because `trunc`{.Agda} makes `V♯`{.Agda} a set.
<!--zh-->
**定义** (`P`{.Agda}) `x`{.Agda} 处的单射性陈述是等级 `ℓ-suc ℓ`{.Agda} 的命题：`V♯`{.Agda} 的两个集合之间的路径是命题，因为 `trunc`{.Agda} 使 `V♯`{.Agda} 成为集合。
<!--ja-->
**定義** (`P`{.Agda}) `x`{.Agda} での単射性の主張はレベル `ℓ-suc ℓ`{.Agda} の命題である。`V♯`{.Agda} の二つの集合の間のパスが命題なのは、`trunc`{.Agda} が `V♯`{.Agda} を集合にするからである。
<!--/-->

```agda
    P : S → hProp (ℓ-suc ℓ)
    P x = ((y : S) → x ∈ᵗ X → y ∈ᵗ X → π x ≡ π y → x ≡ y)
        , isPropΠ λ y → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → trunc x y
```

<!--en-->
**Lemma** (`nullP`{.Agda}) The statement `P x`{.Agda} is null. Suppose an irrefutable proposition `Q`{.Agda} and a proof of `P x`{.Agda} under each proof of `Q`{.Agda}. For given `y`{.Agda}, `xu`{.Agda}, `yu`{.Agda} and `e`{.Agda}, the separation constructor `sep`{.Agda} of the hierarchy turns the paths `x ≡ y`{.Agda} obtained under each proof of `Q`{.Agda} into a path outright.
<!--zh-->
**引理** (`nullP`{.Agda}) 陈述 `P x`{.Agda} 是零化的。设有不可反驳命题 `Q`{.Agda}，以及在 `Q`{.Agda} 的每个证明之下的 `P x`{.Agda} 的证明。对给定的 `y`{.Agda}、`xu`{.Agda}、`yu`{.Agda} 与 `e`{.Agda}，[层级]{.term-ref #hierarchy}的分离构造子 `sep`{.Agda} 把在 `Q`{.Agda} 的每个证明之下得到的路径 `x ≡ y`{.Agda} 变成无条件的路径。
<!--ja-->
**補題** (`nullP`{.Agda}) 主張 `P x`{.Agda} は零化的である。反論不能な命題 `Q`{.Agda} と、`Q`{.Agda} の各証明の下での `P x`{.Agda} の証明が与えられたとする。与えられた `y`{.Agda}、`xu`{.Agda}、`yu`{.Agda}、`e`{.Agda} に対して、[階層]{.term-ref #hierarchy}の分離構成子 `sep`{.Agda} が、`Q`{.Agda} の各証明の下で得られたパス `x ≡ y`{.Agda} を無条件のパスにする。
<!--/-->

```agda
    nullP : (x : S) → isNull ℓ (P x)
    nullP x Q d f y xu yu e = sep Q d x y λ q → f q y xu yu e
```

<!--en-->
The two inclusions that extensionality compares are proved by the recovery lemma, one for each direction.

**Lemma** (`in⊆`{.Agda}) If `z`{.Agda} belongs to `x`{.Agda} and to `X`{.Agda}, and `π x ≡ π y`{.Agda}, then `z`{.Agda} belongs to `y`{.Agda}, provided the induction hypothesis holds for the members of `x`{.Agda}.
<!--zh-->
外延性所比较的两个包含，都由恢复引理证明，每个方向一个。

**引理** (`in⊆`{.Agda}) 若 `z`{.Agda} 属于 `x`{.Agda} 且属于 `X`{.Agda}，并且 `π x ≡ π y`{.Agda}，则只要对 `x`{.Agda} 的元素归纳假设成立，`z`{.Agda} 就属于 `y`{.Agda}。
<!--ja-->
外延性が比べる二つの包含は、復元の補題によって、方向ごとに証明される。

**補題** (`in⊆`{.Agda}) `z`{.Agda} が `x`{.Agda} と `X`{.Agda} に属し、`π x ≡ π y`{.Agda} であるなら、`x`{.Agda} の要素について帰納法の仮定が成り立つ限り、`z`{.Agda} は `y`{.Agda} に属する。
<!--/-->

```agda
    in⊆ : (x y z : S) → x ∈ᵗ X → y ∈ᵗ X → z ∈ᵗ x → z ∈ᵗ X
        → π x ≡ π y → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → z ∈ᵗ y
```

<!--en-->
**Proof** Apply the recovery lemma to the target set `y`{.Agda}. The membership `π z ∈ π y`{.Agda} comes from `π∈-fwd`{.Agda}, which gives `π z ∈ π x`{.Agda}, and the path `e`{.Agda} transports it. For the comparison, let `b`{.Agda} belong to `y`{.Agda} and to `X`{.Agda} with `π b ≡ π z`{.Agda}. The induction hypothesis at the member `z`{.Agda} of `x`{.Agda} gives `z ≡ b`{.Agda} from the reversed path, and `sym`{.Agda} turns it into `b ≡ z`{.Agda}.
<!--zh-->
**证明** 把恢复引理应用于目标集合 `y`{.Agda}。成员关系 `π z ∈ π y`{.Agda} 来自 `π∈-fwd`{.Agda} 给出的 `π z ∈ π x`{.Agda}，再由路径 `e`{.Agda} 传输。对于比较，设 `b`{.Agda} 属于 `y`{.Agda} 且属于 `X`{.Agda}，并且 `π b ≡ π z`{.Agda}。`x`{.Agda} 的元素 `z`{.Agda} 处的归纳假设，对反向的路径给出 `z ≡ b`{.Agda}，`sym`{.Agda} 把它化为 `b ≡ z`{.Agda}。
<!--ja-->
**証明** 復元の補題を目標の集合 `y`{.Agda} に適用する。帰属 `π z ∈ π y`{.Agda} は、`π∈-fwd`{.Agda} が与える `π z ∈ π x`{.Agda} をパス `e`{.Agda} で輸送して得られる。比較については、`b`{.Agda} が `y`{.Agda} と `X`{.Agda} に属し、`π b ≡ π z`{.Agda} であるとする。`x`{.Agda} の要素 `z`{.Agda} での帰納法の仮定が、逆向きのパスから `z ≡ b`{.Agda} を与え、`sym`{.Agda} がそれを `b ≡ z`{.Agda} にする。
<!--/-->

```agda
    in⊆ x y z xu yu zx zu e IH = π∈-recover y z
      (subst (π z ∈ᵗ_) e (π∈-fwd x z zx zu))
      (λ b by bu q → sym (IH z zx b zu bu (sym q)))
```

<!--en-->
**Lemma** (`out⊆`{.Agda}) Conversely, if `z`{.Agda} belongs to `y`{.Agda} and to `X`{.Agda}, and `π y ≡ π x`{.Agda}, then `z`{.Agda} belongs to `x`{.Agda}, again provided the induction hypothesis holds for the members of `x`{.Agda}.
<!--zh-->
**引理** (`out⊆`{.Agda}) 反过来，若 `z`{.Agda} 属于 `y`{.Agda} 且属于 `X`{.Agda}，并且 `π y ≡ π x`{.Agda}，则同样只要对 `x`{.Agda} 的元素归纳假设成立，`z`{.Agda} 就属于 `x`{.Agda}。
<!--ja-->
**補題** (`out⊆`{.Agda}) 逆に、`z`{.Agda} が `y`{.Agda} と `X`{.Agda} に属し、`π y ≡ π x`{.Agda} であるなら、やはり `x`{.Agda} の要素について帰納法の仮定が成り立つ限り、`z`{.Agda} は `x`{.Agda} に属する。
<!--/-->

```agda
    out⊆ : (x y z : S) → x ∈ᵗ X → y ∈ᵗ X → z ∈ᵗ y → z ∈ᵗ X
         → π y ≡ π x → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → z ∈ᵗ x
```

<!--en-->
**Proof** The argument mirrors `in⊆`{.Agda}: apply the recovery lemma to the target set `x`{.Agda}, with `π z ∈ π x`{.Agda} obtained from `π∈-fwd`{.Agda} at the pair `(y , z)`{.Agda} and the path `e`{.Agda}. The comparison is simpler. For `b`{.Agda} in `x`{.Agda} and in `X`{.Agda} with `π b ≡ π z`{.Agda}, the induction hypothesis at `b`{.Agda} gives `b ≡ z`{.Agda} directly.
<!--zh-->
**证明** 论证与 `in⊆`{.Agda} 对称：把恢复引理应用于目标集合 `x`{.Agda}，其中 `π z ∈ π x`{.Agda} 由 `π∈-fwd`{.Agda} 在序对 `(y , z)`{.Agda} 处与路径 `e`{.Agda} 得到。比较更简单。对 `x`{.Agda} 中且在 `X`{.Agda} 中的 `b`{.Agda}，若 `π b ≡ π z`{.Agda}，则 `b`{.Agda} 处的归纳假设直接给出 `b ≡ z`{.Agda}。
<!--ja-->
**証明** 論証は `in⊆`{.Agda} と対称である。復元の補題を目標の集合 `x`{.Agda} に適用し、`π z ∈ π x`{.Agda} は `π∈-fwd`{.Agda} を対 `(y , z)`{.Agda} に適用してパス `e`{.Agda} と合わせて得る。比較はより簡単で、`x`{.Agda} と `X`{.Agda} に属する `b`{.Agda} が `π b ≡ π z`{.Agda} を満たすなら、`b`{.Agda} での帰納法の仮定が `b ≡ z`{.Agda} を直接与える。
<!--/-->

```agda
    out⊆ x y z xu yu zy zu e IH = π∈-recover x z
      (subst (π z ∈ᵗ_) e (π∈-fwd y z zy zu))
      (λ b bx bu q → IH b bx z bu zu q)
```

<!--en-->
**Lemma** (`step-inj`{.Agda}) The induction step of the injectivity statement: if `P`{.Agda} holds for every member of `x`{.Agda}, then it holds for `x`{.Agda}.
<!--zh-->
**引理** (`step-inj`{.Agda}) 单射性陈述的归纳步：若 `P`{.Agda} 对 `x`{.Agda} 的每个元素成立，则它对 `x`{.Agda} 成立。
<!--ja-->
**補題** (`step-inj`{.Agda}) 単射性の主張の帰納段階。`P`{.Agda} が `x`{.Agda} のすべての要素で成り立つなら、`x`{.Agda} でも成り立つ。
<!--/-->

```agda
    step-inj : (x : S) → ((a : S) → a ∈ᵗ x → ⟨ P a ⟩) → ⟨ P x ⟩
```

<!--en-->
**Proof** Let `x`{.Agda} and `y`{.Agda} in `X`{.Agda} and a path `e : π x ≡ π y`{.Agda} be given. The extensionality of `X`{.Agda} concludes `x ≡ y`{.Agda} from two comparisons. The first is `in⊆`{.Agda} at `e`{.Agda}, and the second is `out⊆`{.Agda} at the reversed path `sym e`{.Agda}.
<!--zh-->
**证明** 给定 `X`{.Agda} 中的 `x`{.Agda} 与 `y`{.Agda}，以及路径 `e : π x ≡ π y`{.Agda}。`X`{.Agda} 的外延性由两个比较得出 `x ≡ y`{.Agda}：第一个是 `e`{.Agda} 处的 `in⊆`{.Agda}，第二个是反向路径 `sym e`{.Agda} 处的 `out⊆`{.Agda}。
<!--ja-->
**証明** `X`{.Agda} の `x`{.Agda} と `y`{.Agda}、およびパス `e : π x ≡ π y`{.Agda} が与えられたとする。`X`{.Agda} の外延性が、二つの比較から `x ≡ y`{.Agda} を結論する。第一は `e`{.Agda} での `in⊆`{.Agda}、第二は逆向きのパス `sym e`{.Agda} での `out⊆`{.Agda} である。
<!--/-->

```agda
    step-inj x IH y xu yu e = Xext x y xu yu
      (λ z zu zx → in⊆ x y z xu yu zx zu e IH)
      (λ z zu zy → out⊆ x y z xu yu zy zu (sym e) IH)
```

<!--en-->
**Theorem** (`π-inj`{.Agda}) The collapse is injective on `X`{.Agda}. Induction along membership, `∈-induction`{.Agda}, applies to the null statement `P`{.Agda} (`nullP`{.Agda}) and the induction step `step-inj`{.Agda}.
<!--zh-->
**定理** (`π-inj`{.Agda}) 塌缩在 `X`{.Agda} 上是单射。沿成员关系的归纳 `∈-induction`{.Agda} 适用于零化陈述 `P`{.Agda} (`nullP`{.Agda}) 与归纳步 `step-inj`{.Agda}。
<!--ja-->
**定理** (`π-inj`{.Agda}) 崩壊は `X`{.Agda} 上で単射である。帰属に沿った帰納法 `∈-induction`{.Agda} が、零化的な主張 `P`{.Agda} (`nullP`{.Agda}) と帰納段階 `step-inj`{.Agda} に適用される。
<!--/-->

```agda
    π-inj : (x y : S) → x ∈ᵗ X → y ∈ᵗ X → π x ≡ π y → x ≡ y
    π-inj = ∈-induction P nullP step-inj
```

<!--en-->
**Lemma** (`π∈-bwd`{.Agda}) With injectivity, membership between collapses is reflected: if `π y`{.Agda} belongs to `π x`{.Agda}, then `y`{.Agda} belongs to `x`{.Agda}. The recovery lemma applies, with the comparison `π-inj`{.Agda}, which identifies each `b`{.Agda} that has the same collapse as `y`{.Agda} with `y`{.Agda}.
<!--zh-->
**引理** (`π∈-bwd`{.Agda}) 有了单射性，塌缩之间的成员关系被反映：若 `π y`{.Agda} 属于 `π x`{.Agda}，则 `y`{.Agda} 属于 `x`{.Agda}。恢复引理适用，其比较由 `π-inj`{.Agda} 给出，它把与 `y`{.Agda} 塌缩相同的每个 `b`{.Agda} 都等同于 `y`{.Agda}。
<!--ja-->
**補題** (`π∈-bwd`{.Agda}) 単射性があれば、崩壊の間の帰属は反映される。`π y`{.Agda} が `π x`{.Agda} に属するなら、`y`{.Agda} は `x`{.Agda} に属する。復元の補題が適用でき、その比較は `π-inj`{.Agda} が与える。これは `y`{.Agda} と同じ崩壊をもつ各 `b`{.Agda} を `y`{.Agda} と同一視する。
<!--/-->

```agda
    π∈-bwd : (x y : S) → x ∈ᵗ X → y ∈ᵗ X → π y ∈ᵗ π x → y ∈ᵗ x
    π∈-bwd x y xu yu h = π∈-recover x y h (λ b bx bu q → π-inj b y bu yu q)
```

<!--en-->
**Theorem** (`iso`{.Agda}) For elements `x`{.Agda} and `y`{.Agda} of `X`{.Agda}, `y`{.Agda} belongs to `x`{.Agda} exactly when `π y`{.Agda} belongs to `π x`{.Agda}. The forward implication is `π∈-fwd`{.Agda} and the backward one is `π∈-bwd`{.Agda}. Together with `π-inj`{.Agda}, `πX-member`{.Agda} and `πX-intro`{.Agda}, this is the [isomorphism of structures]{.term-ref #structure-isomorphism}: the collapse maps `X`{.Agda}, with its inherited membership, onto the elements of `πX`{.Agda}, it is injective, and it preserves and reflects membership.
<!--zh-->
**定理** (`iso`{.Agda}) 对 `X`{.Agda} 的元素 `x`{.Agda} 与 `y`{.Agda}，`y`{.Agda} 属于 `x`{.Agda} 当且仅当 `π y`{.Agda} 属于 `π x`{.Agda}。正向蕴涵是 `π∈-fwd`{.Agda}，反向蕴涵是 `π∈-bwd`{.Agda}。连同 `π-inj`{.Agda}、`πX-member`{.Agda} 与 `πX-intro`{.Agda}，这就是[结构同构]{.term-ref #structure-isomorphism}：塌缩把带继承成员关系的 `X`{.Agda} 映到 `πX`{.Agda} 的各元素上，它是单射，并且保持和反映成员关系。
<!--ja-->
**定理** (`iso`{.Agda}) `X`{.Agda} の要素 `x`{.Agda} と `y`{.Agda} について、`y`{.Agda} が `x`{.Agda} に属することと、`π y`{.Agda} が `π x`{.Agda} に属することは同値である。順方向の含意は `π∈-fwd`{.Agda}、逆方向の含意は `π∈-bwd`{.Agda} である。`π-inj`{.Agda}、`πX-member`{.Agda}、`πX-intro`{.Agda} と合わせて、これが[構造の同型]{.term-ref #structure-isomorphism}である。崩壊は、継承された帰属をもつ `X`{.Agda} を `πX`{.Agda} の要素の上に写し、単射であり、帰属を保存し反映する。
<!--/-->

```agda
    iso : (x y : S) → x ∈ᵗ X → y ∈ᵗ X
        → (y ∈ᵗ x → π y ∈ᵗ π x) × (π y ∈ᵗ π x → y ∈ᵗ x)
    iso x y xu yu = (λ yx → π∈-fwd x y yx yu) , π∈-bwd x y xu yu
```

</div>
</details>

<!--en-->
## Transitive sets are fixed

When does the collapse change nothing? Let `Y`{.Agda} be a transitive subset of `X`{.Agda}, that is, every member of `Y`{.Agda} belongs to `X`{.Agda} and `Y`{.Agda} is transitive. Then the filter that defines the collapse discards no member of an element of `Y`{.Agda}, and `π y ≡ y`{.Agda} for every `y`{.Agda} in `Y`{.Agda}. In particular, taking `Y`{.Agda} to be a transitive `X`{.Agda} shows that the collapse fixes `X`{.Agda} pointwise.

**Lemma** (`fixes`{.Agda}) For a subset `Y`{.Agda} of `X`{.Agda} (`Y ⊆ᵗ X`{.Agda}) that is transitive, `π y ≡ y`{.Agda} for every `y`{.Agda} in `Y`{.Agda}. The proof is by induction on membership.
<!--zh-->
## 传递集被固定

塌缩何时什么都不改变？设 `Y`{.Agda} 是 `X`{.Agda} 的传递子集，即 `Y`{.Agda} 的每个元素都属于 `X`{.Agda}，并且 `Y`{.Agda} 是传递的。那么定义塌缩的过滤不会丢弃 `Y`{.Agda} 的元素的任何元素，对 `Y`{.Agda} 中每个 `y`{.Agda} 都有 `π y ≡ y`{.Agda}。特别地，取 `Y`{.Agda} 为传递的 `X`{.Agda}，说明塌缩逐点固定 `X`{.Agda}。

**引理** (`fixes`{.Agda}) 对 `X`{.Agda} 的传递子集 `Y`{.Agda} (`Y ⊆ᵗ X`{.Agda})，`Y`{.Agda} 中每个 `y`{.Agda} 都有 `π y ≡ y`{.Agda}。证明沿成员关系归纳。
<!--ja-->
## 推移的集合は固定される

崩壊が何も変えないのはいつか。`Y`{.Agda} を `X`{.Agda} の推移的部分集合、すなわち `Y`{.Agda} の各要素が `X`{.Agda} に属し、かつ `Y`{.Agda} が推移的であるものとする。このとき、崩壊を定義するフィルターは `Y`{.Agda} の要素の要素を捨てず、`Y`{.Agda} の各 `y`{.Agda} について `π y ≡ y`{.Agda} となる。とくに `Y`{.Agda} を推移的な `X`{.Agda} にとれば、崩壊は `X`{.Agda} を各点で固定する。

**補題** (`fixes`{.Agda}) `X`{.Agda} の推移的な部分集合 `Y`{.Agda} (`Y ⊆ᵗ X`{.Agda}) について、`Y`{.Agda} の各 `y`{.Agda} で `π y ≡ y`{.Agda} である。証明は帰属に関する帰納法による。
<!--/-->

```agda
  fixes : (Y : S) → Y ⊆ᵗ X → isTrans Y → (y : S) → y ∈ᵗ Y → π y ≡ y
```

<!--en-->
**Proof** The statement is an implication whose conclusion is a path, so we apply `∈-induction`{.Agda} to the predicate `F`{.Agda} with its nullness `nullF`{.Agda} and its step `stepF`{.Agda}, defined next.
<!--zh-->
**证明** 我们对谓词 `F`{.Agda} 应用 `∈-induction`{.Agda}，其零化性是 `nullF`{.Agda}，归纳步是 `stepF`{.Agda}，下面依次定义。
<!--ja-->
**証明** 述語 `F`{.Agda} に `∈-induction`{.Agda} を適用する。その零化性は `nullF`{.Agda}、帰納段階は `stepF`{.Agda} であり、順に定義する。
<!--/-->

```agda
  fixes Y YX Ytr = ∈-induction F nullF stepF
    where
```

<!--en-->
The predicate `F`{.Agda} at `y`{.Agda} says that `π y ≡ y`{.Agda} if `y`{.Agda} belongs to `Y`{.Agda}. It is a proposition because `V♯`{.Agda} is a set.
<!--zh-->
谓词 `F`{.Agda} 在 `y`{.Agda} 处说：若 `y`{.Agda} 属于 `Y`{.Agda}，则 `π y ≡ y`{.Agda}。它是命题，因为 `V♯`{.Agda} 是集合。
<!--ja-->
述語 `F`{.Agda} の `y`{.Agda} での主張は、`y`{.Agda} が `Y`{.Agda} に属するなら `π y ≡ y`{.Agda} である、というものである。`V♯`{.Agda} が集合なので、これは命題である。
<!--/-->

```agda
    F : S → hProp (ℓ-suc ℓ)
    F y = (y ∈ᵗ Y → π y ≡ y) , isPropΠ λ _ → trunc _ _
```

<!--en-->
It is null by the same argument as `nullP`{.Agda}: the separation constructor `sep`{.Agda} combines the paths obtained under each proof of an irrefutable proposition.
<!--zh-->
它的零化性与 `nullP`{.Agda} 的论证相同：分离构造子 `sep`{.Agda} 把在不可反驳命题的每个证明之下得到的路径合并起来。
<!--ja-->
その零化性は `nullP`{.Agda} と同じ論証による。分離構成子 `sep`{.Agda} が、反論不能な命題の各証明の下で得られたパスをまとめる。
<!--/-->

```agda
    nullF : (y : S) → isNull ℓ (F y)
    nullF y Q d f yY = sep Q d (π y) y λ q → f q yY
```

<!--en-->
The induction step assumes `π m ≡ m`{.Agda} for the members `m`{.Agda} of `y`{.Agda} that lie in `Y`{.Agda}. To prove `π y ≡ y`{.Agda}, we compare the two sets through the extensionality principle `extensionalV`{.Agda} of the hierarchy: it suffices to show that, for every `x`{.Agda}, the truth values of `x ∈ π y`{.Agda} and `x ∈ y`{.Agda} are equal. By `hProp♯≡`{.Agda} two null propositions are equal as soon as each implies the other, and the two implications are `to`{.Agda} and `from`{.Agda}.
<!--zh-->
归纳步假设对 `y`{.Agda} 的属于 `Y`{.Agda} 的元素 `m`{.Agda} 有 `π m ≡ m`{.Agda}。要证明 `π y ≡ y`{.Agda}，我们通过[层级]{.term-ref #hierarchy}自身的外延性原理 `extensionalV`{.Agda} 比较这两个集合：只需证明对每个 `x`{.Agda}，`x ∈ π y`{.Agda} 与 `x ∈ y`{.Agda} 的真值相等。由 `hProp♯≡`{.Agda}，两个零化命题只要互相蕴涵就相等，这两个蕴涵就是 `to`{.Agda} 与 `from`{.Agda}。
<!--ja-->
帰納段階は、`y`{.Agda} の要素 `m`{.Agda} で `Y`{.Agda} に属するものについて `π m ≡ m`{.Agda} を仮定する。`π y ≡ y`{.Agda} を示すために、[階層]{.term-ref #hierarchy}自身の外延性の原理 `extensionalV`{.Agda} で二つの集合を比べる。すべての `x`{.Agda} について `x ∈ π y`{.Agda} と `x ∈ y`{.Agda} の真理値が等しいことを示せば十分である。`hProp♯≡`{.Agda} により、二つの零化命題は互いに含意し合えば等しく、その二つの含意が `to`{.Agda} と `from`{.Agda} である。
<!--/-->

```agda
    stepF : (y : S) → ((m : S) → m ∈ᵗ y → m ∈ᵗ Y → π m ≡ m) → y ∈ᵗ Y → π y ≡ y
    stepF y IH yY = extensionalV λ x → hProp♯≡ (to x) (from x)
      where
```

<!--en-->
For `to`{.Agda}, let `x`{.Agda} belong to `π y`{.Agda}. The goal `x ∈ y`{.Agda} is null, so `rec♯`{.Agda} eliminates the membership after it is rewritten along `π-compute y`{.Agda}.
<!--zh-->
对于 `to`{.Agda}，设 `x`{.Agda} 属于 `π y`{.Agda}。目标 `x ∈ y`{.Agda} 是零化的，所以沿 `π-compute y`{.Agda} 改写之后，`rec♯`{.Agda} 消去这个成员关系。
<!--ja-->
`to`{.Agda} については、`x`{.Agda} が `π y`{.Agda} に属するとする。ゴール `x ∈ y`{.Agda} は零化的なので、`π-compute y`{.Agda} に沿って書き換えた後、`rec♯`{.Agda} がこの帰属を除去する。
<!--/-->

```agda
      to : (x : S) → x ∈ᵗ π y → x ∈ᵗ y
      to x xπ = rec♯ ((x ∈ y) .fst) ((x ∈ y) .snd) go (subst (x ∈ᵗ_) (π-compute y) xπ)
        where
```

<!--en-->
The elimination gives an index pair `u`{.Agda} whose named member `m`{.Agda} satisfies `π m ≡ x`{.Agda}, and `m`{.Agda} belongs to `y`{.Agda} by `member y`{.Agda}. If `ih'`{.Agda} is the equation `π m ≡ m`{.Agda}, then composing the reversed path `sym ih'`{.Agda} with `π m ≡ x`{.Agda} gives `m ≡ x`{.Agda}, and transport along it carries the membership of `m`{.Agda} in `y`{.Agda} to `x ∈ y`{.Agda}.
<!--zh-->
消去给出索引对 `u`{.Agda}，其所命名的元素 `m`{.Agda} 满足 `π m ≡ x`{.Agda}，并且由 `member y`{.Agda}，`m`{.Agda} 属于 `y`{.Agda}。若 `ih'`{.Agda} 是等式 `π m ≡ m`{.Agda}，则把反向路径 `sym ih'`{.Agda} 与 `π m ≡ x`{.Agda} 复合，得到 `m ≡ x`{.Agda}，沿它传输，把 `m`{.Agda} 属于 `y`{.Agda} 带到 `x ∈ y`{.Agda}。
<!--ja-->
除去は添字の組 `u`{.Agda} を与え、その名指す要素 `m`{.Agda} は `π m ≡ x`{.Agda} を満たし、`member y`{.Agda} により `y`{.Agda} に属する。`ih'`{.Agda} を等式 `π m ≡ m`{.Agda} とすれば、逆向きのパス `sym ih'`{.Agda} と `π m ≡ x`{.Agda} を合成して `m ≡ x`{.Agda} が得られ、それに沿った輸送が、`m`{.Agda} の `y`{.Agda} への帰属を `x ∈ y`{.Agda} に運ぶ。
<!--/-->

```agda
        go : Σ[ p ∶ Fiber y ] (π (⟪ y ⟫↪ (p .fst)) ≡ x) → x ∈ᵗ y
        go u = subst (_∈ᵗ y) (sym ih' ∙ u .snd) (member y (u .fst .fst))
          where
```

<!--en-->
The equation `ih'`{.Agda} is the induction hypothesis at the member `m`{.Agda} of `y`{.Agda}. It applies because `m`{.Agda} also belongs to `Y`{.Agda}, by the transitivity `Ytr`{.Agda} of `Y`{.Agda} applied to `m ∈ y`{.Agda} and `y ∈ Y`{.Agda}.
<!--zh-->
等式 `ih'`{.Agda} 是 `y`{.Agda} 的元素 `m`{.Agda} 处的归纳假设。它之所以适用，是因为 `m`{.Agda} 也属于 `Y`{.Agda}，这由 `Y`{.Agda} 的传递性 `Ytr`{.Agda} 作用于 `m ∈ y`{.Agda} 与 `y ∈ Y`{.Agda} 得到。
<!--ja-->
等式 `ih'`{.Agda} は、`y`{.Agda} の要素 `m`{.Agda} での帰納法の仮定である。`m`{.Agda} が `Y`{.Agda} にも属するので適用でき、これは `Y`{.Agda} の推移性 `Ytr`{.Agda} を `m ∈ y`{.Agda} と `y ∈ Y`{.Agda} に適用して得られる。
<!--/-->

```agda
          ih' : π (⟪ y ⟫↪ (u .fst .fst)) ≡ ⟪ y ⟫↪ (u .fst .fst)
          ih' = IH (⟪ y ⟫↪ (u .fst .fst)) (member y (u .fst .fst))
                   (Ytr {x = y} {y = ⟪ y ⟫↪ (u .fst .fst)} (member y (u .fst .fst)) yY)
```

<!--en-->
For `from`{.Agda}, let `x`{.Agda} belong to `y`{.Agda}; the goal is `x ∈ π y`{.Agda}. The induction hypothesis gives `π x ≡ x`{.Agda}. Since `x`{.Agda} belongs to `Y`{.Agda}, which is proved below, it also belongs to `X`{.Agda} because `Y ⊆ᵗ X`{.Agda}. Then `π∈-fwd`{.Agda} gives `π x ∈ π y`{.Agda}, and transport along `π x ≡ x`{.Agda} gives `x ∈ π y`{.Agda}.
<!--zh-->
对于 `from`{.Agda}，设 `x`{.Agda} 属于 `y`{.Agda}，目标是 `x ∈ π y`{.Agda}。归纳假设给出 `π x ≡ x`{.Agda}。下面将证明 `x`{.Agda} 属于 `Y`{.Agda}，因为 `Y ⊆ᵗ X`{.Agda}，它也属于 `X`{.Agda}。于是 `π∈-fwd`{.Agda} 给出 `π x ∈ π y`{.Agda}，沿 `π x ≡ x`{.Agda} 传输得到 `x ∈ π y`{.Agda}。
<!--ja-->
`from`{.Agda} については、`x`{.Agda} が `y`{.Agda} に属するとし、ゴールは `x ∈ π y`{.Agda} である。帰納法の仮定が `π x ≡ x`{.Agda} を与える。`x`{.Agda} が `Y`{.Agda} に属することは下で示すが、`Y ⊆ᵗ X`{.Agda} なのでそれは `X`{.Agda} にも属する。すると `π∈-fwd`{.Agda} が `π x ∈ π y`{.Agda} を与え、`π x ≡ x`{.Agda} に沿った輸送が `x ∈ π y`{.Agda} を与える。
<!--/-->

```agda
      from : (x : S) → x ∈ᵗ y → x ∈ᵗ π y
      from x xy = subst (_∈ᵗ π y) (IH x xy x∈Y) (π∈-fwd y x xy (YX x x∈Y))
        where
```

<!--en-->
The membership of `x`{.Agda} in `Y`{.Agda} is the transitivity of `Y`{.Agda} applied to `x ∈ y`{.Agda} and `y ∈ Y`{.Agda}.
<!--zh-->
`x`{.Agda} 属于 `Y`{.Agda}，这是 `Y`{.Agda} 的传递性作用于 `x ∈ y`{.Agda} 与 `y ∈ Y`{.Agda}。
<!--ja-->
`x`{.Agda} が `Y`{.Agda} に属することは、`Y`{.Agda} の推移性を `x ∈ y`{.Agda} と `y ∈ Y`{.Agda} に適用したものである。
<!--/-->

```agda
        x∈Y : x ∈ᵗ Y
        x∈Y = Ytr {x = y} {y = x} xy yY
```

</div>
</details>

<!--en-->
## Recap

The collapse `π`{.Agda} of a set `X`{.Agda} is defined by recursion on membership (`step`{.Agda}, `π-compute`{.Agda}). Its range `πX`{.Agda} is a transitive set (`πX-trans`{.Agda}), whose members are exactly the collapses of the elements of `X`{.Agda} (`πX-member`{.Agda}, `πX-intro`{.Agda}). The collapse sends membership to membership (`π∈-fwd`{.Agda}). When `X`{.Agda} is extensional it is injective on `X`{.Agda} (`π-inj`{.Agda}) and reflects membership (`π∈-bwd`{.Agda}), so that `X`{.Agda}, with its inherited membership, is isomorphic to the transitive set `πX`{.Agda} (`iso`{.Agda}). A transitive subset of `X`{.Agda} is fixed pointwise (`fixes`{.Agda}). Thus an extensional set is, up to isomorphism of structures, a transitive set with its true membership.
<!--zh-->
## 小结

集合 `X`{.Agda} 的塌缩 `π`{.Agda} 沿成员关系递归定义 (`step`{.Agda}、`π-compute`{.Agda})。它的值域 `πX`{.Agda} 是传递集 (`πX-trans`{.Agda})，其元素恰是 `X`{.Agda} 的元素的塌缩 (`πX-member`{.Agda}、`πX-intro`{.Agda})。塌缩把成员关系送到成员关系 (`π∈-fwd`{.Agda})。当 `X`{.Agda} 是外延的时，它在 `X`{.Agda} 上单射 (`π-inj`{.Agda}) 并反映成员关系 (`π∈-bwd`{.Agda})，于是带继承成员关系的 `X`{.Agda} 同构于传递集 `πX`{.Agda} (`iso`{.Agda})。`X`{.Agda} 的传递子集被逐点固定 (`fixes`{.Agda})。因此，外延集合在结构同构的意义下，就是带真正成员关系的传递集。
<!--ja-->
## まとめ

集合 `X`{.Agda} の崩壊 `π`{.Agda} は、帰属に関する再帰で定義される (`step`{.Agda}、`π-compute`{.Agda})。その値域 `πX`{.Agda} は推移的集合であり (`πX-trans`{.Agda})、その要素はちょうど `X`{.Agda} の要素の崩壊である (`πX-member`{.Agda}、`πX-intro`{.Agda})。崩壊は帰属を帰属に送る (`π∈-fwd`{.Agda})。`X`{.Agda} が外延的なら、崩壊は `X`{.Agda} 上で単射であり (`π-inj`{.Agda})、帰属を反映する (`π∈-bwd`{.Agda})。したがって継承された帰属をもつ `X`{.Agda} は推移的集合 `πX`{.Agda} と同型である (`iso`{.Agda})。`X`{.Agda} の推移的部分集合は各点で固定される (`fixes`{.Agda})。こうして、外延的な集合は、構造の同型を除いて、真の帰属をもつ推移的集合である。
<!--/-->
