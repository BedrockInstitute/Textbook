```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Uniform satisfaction over all codes
<!--zh-->
# 全部编码上的一致满足关系
<!--ja-->
# 全コード上の一様な充足関係
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
A consumer of internal satisfaction arrives holding a code, not the formula that produced it, and two codes need not be subcodes of any common formula. Satisfaction is therefore wanted as a single table whose domain is the whole set of codes. This chapter turns the satisfaction graph into a recursion `satRec`{.Agda} on the set `AllCodes`{.Agda}, which gives one value at every code, the uniform satisfaction. We prove with `val-at`{.Agda} that this value at the key of a formula is the set `Sat`{.Agda} of that formula, and with `val-sat`{.Agda} that membership in it agrees with semantic satisfaction. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
满足关系的使用者拿到的是码，而不是产生它的那条公式，并且两个码不一定是某条公共公式的子码。因此需要的是一张以全部码之集为定义域的表。本章把满足关系图变成 `AllCodes`{.Agda} 之集上的递归 `satRec`{.Agda}，它在每个码处给出一个取值，即一致满足关系。本章用 `val-at`{.Agda} 证明，该取值在一条公式的键处恰是这条公式的集合 `Sat`{.Agda}，并用 `val-sat`{.Agda} 证明属于该取值与语义上的满足关系一致。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
内部の充足関係を使う側が手にするのは、それを生んだ論理式ではなく符号であり、二つの符号が共通の論理式の部分符号であるとは限らない。したがって充足関係は、すべての符号の集合を定義域とする一つの表として求められる。本章は充足関係のグラフを、集合 `AllCodes`{.Agda} 上の再帰 `satRec`{.Agda} に変える。この再帰はすべての符号に一つずつ値を与え、これが一様な充足関係である。`val-at`{.Agda} により、論理式の鍵でのこの値がその論理式の集合 `Sat`{.Agda} であることを、`val-sat`{.Agda} により、この値への所属が意味論的な充足関係と一致することを証明する。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.UniformSatisfaction {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; _⊨̃_ )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Coding.Model {ℓ} Ω♯r using ( domAt; domAt-intro; domAt-out )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} ds Ω♯r
  using ( intoL; asConst; Sat-spec ) renaming ( graph to envGraph )
open import L.Coding.SatisfactionTable {ℓ} ds Ω♯r
  using ( keyʟ; slot; satTable; total; inSlot; entry-in )
open import L.Coding.SlotClosure {ℓ} ds Ω♯r using ( slotClosed )
open import L.Coding.EnvironmentTower {ℓ} ds Ω♯r using ( towerAt; module Tower; module TowerHolds )
open import L.Coding.Quantification {ℓ} Ω♯r using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags )
open import L.Coding.PinnedRecursion {ℓ} ds Ω♯r using ( module SatSoundC; module SlotHolds ) renaming ( keyBridge to keyBridge' )
open import L.Coding.SatisfactionGraph {ℓ} ds Ω♯r using
  ( satGraph; graph-in; graph-out; Bi; Ti; Ci; Ei; NN; ev; numν; numTags )
open import L.Coding.CodeSet {ℓ} ds Ω♯r
  using ( keyS; AllCodes; AllCodes-out; key∈AllCodes )
open import L.Recursion {ℓ} ds Ω♯r using ( Recursion; mereFunct; module Of )
```

<!--en-->
Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}, membership between elements of `S`{.Agda} is `x ∈ˢ y`{.Agda}, and satisfaction in the constructible universe is `γ ⊨̃ φ`{.Agda}, the shared satisfaction relation imported from `L.Constructible`{.Agda}.
<!--zh-->
可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}，`S`{.Agda} 的元素之间的成员关系记作 `x ∈ˢ y`{.Agda}，可构造宇宙中的满足关系记作 `γ ⊨̃ φ`{.Agda}，即从 `L.Constructible`{.Agda} 导入的共用满足关系。
<!--ja-->
構成可能宇宙の要素は、構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda}、`S`{.Agda} の要素の間の帰属関係は `x ∈ˢ y`{.Agda}、構成可能宇宙での充足関係は `γ ⊨̃ φ`{.Agda} と書き、最後のものは `L.Constructible`{.Agda} から取り込む共有の充足関係である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Naming the key of a formula

By definition, a member of `AllCodes A`{.Agda} is the key of some formula over the members of `A`{.Agda}. To read the value of the recursion at a given formula, a consumer has to name that member. The obvious name is the key `keyS A ψ`{.Agda}, but the key unfolds into a construction on the code of `ψ`{.Agda}, and such a construction does not belong inside a goal. We therefore seal the name with `opaque`: the element `keyIn ψ`{.Agda} of `L` can be mentioned in a type without being unfolded, and it comes with the two facts that a consumer needs.
<!--zh-->
## 给公式的键命名

按定义，`AllCodes A`{.Agda} 的成员是以 `A`{.Agda} 的成员为常元的某条公式的键。要读取递归在给定公式处的取值，使用者必须给这个成员命名。显然的名字是键 `keyS A ψ`{.Agda}，但键会展开成对 `ψ`{.Agda} 的码所作的一个构造，这样的构造不宜出现在目标之中。因此我们用 `opaque` 封存这个名字：`L` 的元素 `keyIn ψ`{.Agda} 可以出现在类型里而不被展开，并且附带使用者需要的两个事实。
<!--ja-->
## 論理式の鍵に名前を付ける

定義により、`AllCodes A`{.Agda} の要素は、`A`{.Agda} の要素を定数とするある論理式の鍵である。与えられた論理式での再帰の値を読むには、使う側がその要素に名前を付けなければならない。自然な名前は鍵 `keyS A ψ`{.Agda} だが、鍵は `ψ`{.Agda} の符号に対する構成へと展開され、そのような構成はゴールの中に置きたくない。そこで名前を `opaque` で封じる。`L` の要素 `keyIn ψ`{.Agda} は、展開されずに型の中で言及でき、使う側が必要とする二つの事実を伴う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`keyIn`{.Agda}) The sealed key of a formula `ψ`{.Agda} over the members of `A`{.Agda} is the key `keyS A ψ`{.Agda}, made opaque.
<!--zh-->
**构造** (`keyIn`{.Agda}) 以 `A`{.Agda} 的成员为常元的公式 `ψ`{.Agda} 的封存键，是被设为不透明的键 `keyS A ψ`{.Agda}。
<!--ja-->
**構成** (`keyIn`{.Agda}) `A`{.Agda} の要素を定数とする論理式 `ψ`{.Agda} の封じた鍵は、opaque にした鍵 `keyS A ψ`{.Agda} である。
<!--/-->

```agda
  opaque
    keyIn : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
    keyIn ψ = keyS A ψ
```

<!--en-->
**Lemma** (`keyIn≡`{.Agda}) The underlying set of the sealed key is the underlying set of `keyS A ψ`{.Agda}. The equation holds by `refl`{.Agda} inside the opaque block, where the definition is visible, and it is the only way for a consumer to look through the seal.
<!--zh-->
**引理** (`keyIn≡`{.Agda}) 封存键的[底层]{.gloss}集合就是 `keyS A ψ`{.Agda} 的[底层]{.gloss}集合。这个等式在不透明块之内，即定义可见之处，由 `refl`{.Agda} 得到；使用者要看穿这一封存，也只有通过它。
<!--ja-->
**補題** (`keyIn≡`{.Agda}) 封じた鍵の基礎となる集合は、`keyS A ψ`{.Agda} の基礎となる集合である。この等式は、定義が見える opaque ブロックの内側で `refl`{.Agda} により成り立ち、使う側が封印の向こうを見るための唯一の手段である。
<!--/-->

```agda
    keyIn≡ : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n) → (keyIn ψ) .fst ≡ (keyS A ψ) .fst
    keyIn≡ ψ = refl
```

<!--en-->
**Lemma** (`keyIn∈`{.Agda}) The sealed key belongs to `AllCodes A`{.Agda}. This is `key∈AllCodes`{.Agda}, the membership theorem for the key of a formula.
<!--zh-->
**引理** (`keyIn∈`{.Agda}) 封存键属于 `AllCodes A`{.Agda}。这就是关于公式的键的成员关系定理 `key∈AllCodes`{.Agda}。
<!--ja-->
**補題** (`keyIn∈`{.Agda}) 封じた鍵は `AllCodes A`{.Agda} に属する。これは論理式の鍵についての所属の定理 `key∈AllCodes`{.Agda} である。
<!--/-->

```agda
    keyIn∈ : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n) → ⟨ keyIn ψ ∈ˢ AllCodes A ⟩♯
    keyIn∈ ψ = key∈AllCodes A ψ
```

</div>
</details>

<!--en-->
## Two presentations of a key

The domain `AllCodes A`{.Agda} consists of keys in the coding of the hierarchy, `keyS A ψ`{.Agda}, for formulas `ψ`{.Agda} over the alphabet `⟪ A .fst ⟫`{.Agda}. The satisfaction table, however, is indexed by keys in the coding of the model, `keyʟ`{.Agda}, for formulas whose constants are elements of `S`{.Agda}. A formula over the alphabet becomes a formula of the second kind by `mapFo (asConst A)`{.Agda}, which replaces each index by the member it names. The bridge says that the two keys have the same underlying set.
<!--zh-->
## 键的两种呈现

定义域 `AllCodes A`{.Agda} 由[层级]{.term-ref #hierarchy}编码下的键 `keyS A ψ`{.Agda} 组成，其中 `ψ`{.Agda} 是字母表 `⟪ A .fst ⟫`{.Agda} 上的公式。然而满足关系表是以模型编码下的键 `keyʟ`{.Agda} 为索引的，对应的公式以 `S`{.Agda} 的元素为常元。字母表上的公式经 `mapFo (asConst A)`{.Agda} 变成第二种公式，它把每个下标换成它所指的成员。这座桥说明两种键有相同的[底层]{.gloss}集合。
<!--ja-->
## 鍵の二つの提示

定義域 `AllCodes A`{.Agda} は、階層の符号化での鍵 `keyS A ψ`{.Agda} からなる。ここで `ψ`{.Agda} はアルファベット `⟪ A .fst ⟫`{.Agda} 上の論理式である。一方、充足関係表は、モデルの符号化での鍵 `keyʟ`{.Agda} で添字づけられ、対応する論理式は `S`{.Agda} の要素を定数とする。アルファベット上の論理式は、各添字をそれが指す要素に置き換える `mapFo (asConst A)`{.Agda} によって第二の種類の論理式になる。橋は、二つの鍵の基礎となる集合が等しいと述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`keyBridge`{.Agda}) For a formula `ψ`{.Agda} over the alphabet of `A`{.Agda}, the underlying sets of `keyS A ψ`{.Agda} and of `keyʟ (mapFo (asConst A) ψ)`{.Agda} are equal.
<!--zh-->
**引理** (`keyBridge`{.Agda}) 对字母表为 `A`{.Agda} 的公式 `ψ`{.Agda}，`keyS A ψ`{.Agda} 与 `keyʟ (mapFo (asConst A) ψ)`{.Agda} 的[底层]{.gloss}集合相等。
<!--ja-->
**補題** (`keyBridge`{.Agda}) `A`{.Agda} のアルファベット上の論理式 `ψ`{.Agda} について、`keyS A ψ`{.Agda} と `keyʟ (mapFo (asConst A) ψ)`{.Agda} の基礎となる集合は等しい。
<!--/-->

```agda
  keyBridge : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            → (keyS A ψ) .fst ≡ (keyʟ (mapFo (asConst A) ψ)) .fst
```

<!--en-->
**Proof** The statement is the bridge `keyBridge'`{.Agda} of the chapter on pinned recursion, applied at `A`{.Agda}. Here the alphabet is the only parameter, so a later chapter can use the bridge at a carrier that it holds in a slot.
<!--zh-->
**证明** 这一陈述就是固定递归一章中的桥 `keyBridge'`{.Agda} 在 `A`{.Agda} 处的取值。这里字母表是唯一的参数，所以后文可以在它放在槽位里的载体处使用这座桥。
<!--ja-->
**証明** この主張は、固定された再帰の章の橋 `keyBridge'`{.Agda} を `A`{.Agda} で用いたものである。ここではアルファベットが唯一の引数なので、後の章は、スロットに入った台でこの橋を使える。
<!--/-->

```agda
  keyBridge = keyBridge' A
```

</div>
</details>

<!--en-->
## The canonical frame of a formula

In the previous chapter the satisfaction graph binds fourteen sets in front of the caller's environment. For a formula `φ`{.Agda} over `S`{.Agda}, the satisfaction table of `φ`{.Agda} supplies a canonical filling of that frame: the standard numerals as tags, the environment tower over `B`{.Agda}, the slot of `φ`{.Agda} as the key set, the table `satTable B φ`{.Agda} of entries, and `B`{.Agda} itself as the carrier. The three lemmas below show that this filling meets the frame conditions that can be verified directly.
<!--zh-->
## 公式的典范框架

上一章中，满足关系图在调用者的环境之前约束十四个集合。对 `S`{.Agda} 上的公式 `φ`{.Agda}，`φ`{.Agda} 的满足关系表给出该框架的一种典范填充：以标准数码为标签，以 `B`{.Agda} 上的环境塔为塔，以 `φ`{.Agda} 的槽为键集，以条目表 `satTable B φ`{.Agda} 为表，并以 `B`{.Agda} 自身为载体。下面三个引理说明，这一填充满足可以直接验证的框架条件。
<!--ja-->
## 論理式の標準的なフレーム

前章で、充足関係のグラフは呼び出し側の環境の前に十四個の集合を束縛した。`S`{.Agda} 上の論理式 `φ`{.Agda} については、`φ`{.Agda} の充足関係表がこのフレームの標準的な充填を与える。タグは標準的な数項、塔は `B`{.Agda} 上の環境の塔、鍵集合は `φ`{.Agda} のスロット、表は項目の表 `satTable B φ`{.Agda}、台は `B`{.Agda} 自身である。以下の三つの補題は、この充填が直接検証できるフレームの条件を満たすことを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`fr`{.Agda}) The environment `fr φ γ`{.Agda} is the canonical filling put in front of the caller's environment `γ`{.Agda}.
<!--zh-->
**构造** (`fr`{.Agda}) 环境 `fr φ γ`{.Agda} 是把典范填充放在调用者环境 `γ`{.Agda} 之前所得的环境。
<!--ja-->
**構成** (`fr`{.Agda}) 環境 `fr φ γ`{.Agda} は、標準的な充填を呼び出し側の環境 `γ`{.Agda} の前に置いたものである。
<!--/-->

```agda
  fr : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → Vec S (14 + n)
  fr φ γ = ev numν (Tower.tower B) (slot B φ) (satTable B φ) B γ
```

<!--en-->
**Lemma** (`frTags`{.Agda}) The tags of the canonical frame are calibrated. This is `numTags`{.Agda}, which holds for any choice of the other sets.
<!--zh-->
**引理** (`frTags`{.Agda}) 典范框架的标签已校准。这就是 `numTags`{.Agda}，对其余集合的任何取法都成立。
<!--ja-->
**補題** (`frTags`{.Agda}) 標準的なフレームのタグは校正されている。これは `numTags`{.Agda} であり、他の集合をどう選んでも成り立つ。
<!--/-->

```agda
  frTags : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → Tags (fr φ γ) NN
  frTags φ γ = numTags (Tower.tower B) (slot B φ) (satTable B φ) B γ
```

<!--en-->
**Lemma** (`frTow`{.Agda}) The canonical frame satisfies `towerAt`{.Agda}. The lemma `TowerHolds.holds`{.Agda} proves this once the positions of the carrier, of the tower and of the numeral zero hold the expected sets, and each of the three conditions is `refl`{.Agda} here.
<!--zh-->
**引理** (`frTow`{.Agda}) 典范框架满足 `towerAt`{.Agda}。只要载体、塔和数码零的位置保存了预期的集合，`TowerHolds.holds`{.Agda} 就证明这一点；在这里三个条件各自是 `refl`{.Agda}。
<!--ja-->
**補題** (`frTow`{.Agda}) 標準的なフレームは `towerAt`{.Agda} を満たす。台、塔、数項の零の位置が期待される集合を保持していれば、`TowerHolds.holds`{.Agda} がこれを証明する。ここでは三つの条件はそれぞれ `refl`{.Agda} である。
<!--/-->

```agda
  frTow : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → ⟨ fr φ γ ⊨̃ towerAt Ei Bi (NN f0) ⟩♯
  frTow φ γ = TowerHolds.holds Ei Bi (NN f0) (fr φ γ) B refl refl refl
```

<!--en-->
**Lemma** (`frDom`{.Agda}) The key set of the canonical frame is exactly the domain of its table: `domAt Ti Ci`{.Agda} holds. By `domAt-intro`{.Agda} it suffices to give, for each `z`{.Agda}, two implications between having a value in the table and belonging to the slot.
<!--zh-->
**引理** (`frDom`{.Agda}) 典范框架的键集恰是它的表的定义域：`domAt Ti Ci`{.Agda} 成立。由 `domAt-intro`{.Agda}，只需对每个 `z`{.Agda} 给出两个蕴含，联系在表中有取值与属于槽。
<!--ja-->
**補題** (`frDom`{.Agda}) 標準的なフレームの鍵集合は、その表の定義域にちょうど一致する。すなわち `domAt Ti Ci`{.Agda} が成り立つ。`domAt-intro`{.Agda} により、各 `z`{.Agda} について、表に値をもつこととスロットに属することを結ぶ二つの含意を与えれば十分である。
<!--/-->

```agda
  frDom : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → ⟨ fr φ γ ⊨̃ domAt Ti Ci ⟩♯
```

<!--en-->
**Proof** A value in the table is a sheaf existential, and the goal is a membership, so `recΩ`{.Agda} opens it and `inSlot`{.Agda} puts the key in the slot. In the other direction `total`{.Agda} gives a value for each key of the slot.
<!--zh-->
**证明** 表中的取值是层化存在量化，而目标是成员关系，所以 `recΩ`{.Agda} 将其打开，`inSlot`{.Agda} 把键放进槽中。反方向由 `total`{.Agda} 为槽中的每个键给出取值。
<!--ja-->
**証明** 表の値は層化存在量化であり、ゴールは帰属なので、`recΩ`{.Agda} がそれを開き、`inSlot`{.Agda} が鍵をスロットに入れる。逆向きは、`total`{.Agda} がスロットの各鍵に値を与える。
<!--/-->

```agda
  frDom φ γ = domAt-intro Ti Ci (fr φ γ)
    (λ z → (λ h → recΩ (z .fst ∈ (slot B φ) .fst)
              (λ { (w , hw) → inSlot B φ (z .fst) (w .fst) hw }) h)
         , (λ h → total B φ (z .fst) h))
```

</div>
</details>

<!--en-->
## Existence and uniqueness at a formula

To use `satGraph B`{.Agda} as the graph of a recursion, we need to show that at the key of a formula there is exactly one value. Both halves concern a formula `ψ`{.Agda} over the alphabet of `B`{.Agda}, its translation `toB ψ`{.Agda} into a formula over `S`{.Agda}, and a member `x`{.Agda} whose underlying set is the key of that translation. Existence is shown by the canonical frame of `toB ψ`{.Agda}, and uniqueness by the pinned recursion of the earlier chapter. The two helpers are private, because they matter only for the recursion that follows.
<!--zh-->
## 公式处的存在与唯一

要把 `satGraph B`{.Agda} 当作递归的图来用，需要证明在一条公式的键处恰有一个取值。两半都涉及字母表为 `B`{.Agda} 的公式 `ψ`{.Agda}、它在 `S`{.Agda} 上的翻译 `toB ψ`{.Agda}，以及一个[底层]{.gloss}集合是该翻译之键的成员 `x`{.Agda}。存在性由 `toB ψ`{.Agda} 的典范框架给出，唯一性由前面章节的固定递归给出。两个辅助定义是私有的，因为它们只为随后的递归服务。
<!--ja-->
## 論理式での存在と一意性

`satGraph B`{.Agda} を再帰のグラフとして用いるには、論理式の鍵でちょうど一つの値があることを示す必要がある。どちらの半分も、`B`{.Agda} のアルファベット上の論理式 `ψ`{.Agda}、その `S`{.Agda} 上への翻訳 `toB ψ`{.Agda}、そして基礎となる集合がその翻訳の鍵である要素 `x`{.Agda} に関わる。存在は `toB ψ`{.Agda} の標準的なフレームにより、一意性は先の章の固定された再帰により示す。二つの補助定義は、続く再帰のためだけに必要なので非公開にする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`toB`{.Agda}) The translation of a formula over the alphabet of `B`{.Agda} replaces its constants by the members of `B`{.Agda} that they index.
<!--zh-->
**构造** (`toB`{.Agda}) 字母表为 `B`{.Agda} 的公式的翻译，把它的常元换成所指的 `B`{.Agda} 的成员。
<!--ja-->
**構成** (`toB`{.Agda}) `B`{.Agda} のアルファベット上の論理式の翻訳は、その定数を、それが指す `B`{.Agda} の要素に置き換える。
<!--/-->

```agda
  private
    toB : ∀ {n} → Formula ⟪ B .fst ⟫ n → Formula S n
    toB = mapFo (asConst B)
```

<!--en-->
**Lemma** (`exists`{.Agda}) Let `x`{.Agda} have the key of `toB ψ`{.Agda} as its underlying set. Then the pair of `x`{.Agda} and the set `Sat B (toB ψ)`{.Agda} satisfies the graph `satGraph B`{.Agda}.
<!--zh-->
**引理** (`exists`{.Agda}) 设 `x`{.Agda} 的[底层]{.gloss}集合是 `toB ψ`{.Agda} 的键。那么 `x`{.Agda} 与集合 `Sat B (toB ψ)`{.Agda} 满足图 `satGraph B`{.Agda}。
<!--ja-->
**補題** (`exists`{.Agda}) `x`{.Agda} の基礎となる集合が `toB ψ`{.Agda} の鍵であるとする。このとき、`x`{.Agda} と集合 `Sat B (toB ψ)`{.Agda} の対はグラフ `satGraph B`{.Agda} を満たす。
<!--/-->

```agda
    exists : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) → x .fst ≡ (keyʟ (toB ψ)) .fst
           → ⟨ (Sat B (toB ψ) ∷ x ∷ []) ⊨̃ satGraph B ⟩♯
```

<!--en-->
**Proof** We apply `graph-in`{.Agda} to the canonical frame of `toB ψ`{.Agda}, introduced by `∣_∣♯`{.Agda}. The twelve components of the witness follow the order of the record. The tags are `numν`{.Agda}, the tower is `Tower.tower B`{.Agda}, the key set is the slot of `toB ψ`{.Agda}, and the table is its satisfaction table.
<!--zh-->
**证明** 我们把 `graph-in`{.Agda} 用于 `toB ψ`{.Agda} 的典范框架，并以 `∣_∣♯`{.Agda} 引入。见证的十二个分量依记录的顺序排列。标签是 `numν`{.Agda}，塔是 `Tower.tower B`{.Agda}，键集是 `toB ψ`{.Agda} 的槽，表是它的满足关系表。
<!--ja-->
**証明** `toB ψ`{.Agda} の標準的なフレームに `graph-in`{.Agda} を適用し、`∣_∣♯`{.Agda} で導入する。証人の十二個の成分は、記録の順に並ぶ。タグは `numν`{.Agda}、塔は `Tower.tower B`{.Agda}、鍵集合は `toB ψ`{.Agda} のスロット、表はその充足関係表である。
<!--/-->

```agda
    exists {n} ψ x k = graph-in B x (Sat B (toB ψ))
      ∣ numν
      , (Tower.tower B
      , (slot B (toB ψ)
      , (satTable B (toB ψ)
```

<!--en-->
The carrier is `B`{.Agda}, with the equation `refl`{.Agda}.
<!--zh-->
载体是 `B`{.Agda}，对应的等式是 `refl`{.Agda}。
<!--ja-->
台は `B`{.Agda} で、その等式は `refl`{.Agda} である。
<!--/-->

```agda
      , (B
      , (refl
```

<!--en-->
Then come the calibration `frTags`{.Agda}, the tower `frTow`{.Agda}, the closure `slotClosed`{.Agda} of the slot, and the domain `frDom`{.Agda}.
<!--zh-->
随后是校准 `frTags`{.Agda}、塔 `frTow`{.Agda}、槽的封闭性 `slotClosed`{.Agda} 和定义域 `frDom`{.Agda}。
<!--ja-->
続いて、校正 `frTags`{.Agda}、塔 `frTow`{.Agda}、スロットの閉性 `slotClosed`{.Agda}、定義域 `frDom`{.Agda} が来る。
<!--/-->

```agda
      , (frTags B (toB ψ) δ2
      , (frTow B (toB ψ) δ2
      , (slotClosed B (toB ψ) (Tower.tower B ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
            ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ Sat B (toB ψ) ∷ x ∷ [])
      , (frDom B (toB ψ) δ2
```

<!--en-->
The query entry is `entry-in`{.Agda}, the membership of the entry of `toB ψ`{.Agda} in its own table, transported along the equation of `x`{.Agda} with the key. The last component is [tableAt](L.Coding.SatisfactionClauses.html#tableAt){.Agda}, given by `SlotHolds.holds`{.Agda}. The local environment `δ2`{.Agda} holds the value and the key.
<!--zh-->
查询的条目是 `entry-in`{.Agda}，即 `toB ψ`{.Agda} 的条目属于它自己的表，再沿 `x`{.Agda} 与键的等式传输。最后一个分量是 [tableAt](L.Coding.SatisfactionClauses.html#tableAt){.Agda}，由 `SlotHolds.holds`{.Agda} 给出。局部环境 `δ2`{.Agda} 存放取值与键。
<!--ja-->
問い合わせの項目は `entry-in`{.Agda}、すなわち `toB ψ`{.Agda} の項目がそれ自身の表に属することを、`x`{.Agda} と鍵の等式に沿って輸送したものである。最後の成分は [tableAt](L.Coding.SatisfactionClauses.html#tableAt){.Agda} で、`SlotHolds.holds`{.Agda} が与える。局所的な環境 `δ2`{.Agda} は値と鍵を保持する。
<!--/-->

```agda
      , (subst (λ w → pr w ((Sat B (toB ψ)) .fst) ∈ᵗ (satTable B (toB ψ)) .fst) (sym k)
            (entry-in B (toB ψ))
      , SlotHolds.holds B Ti Bi Ci Ei NN (fr B (toB ψ) δ2) refl
          (frTags B (toB ψ) δ2) (frTow B (toB ψ) δ2) ψ refl refl)))))))))) ∣♯
      where δ2 = Sat B (toB ψ) ∷ x ∷ []
```

<!--en-->
**Lemma** (`unique`{.Agda}) With the same `x`{.Agda}, any `y`{.Agda} that satisfies the graph `satGraph B`{.Agda} together with `x`{.Agda} equals `Sat B (toB ψ)`{.Agda}.
<!--zh-->
**引理** (`unique`{.Agda}) 对同一个 `x`{.Agda}，任何与 `x`{.Agda} 一起满足图 `satGraph B`{.Agda} 的 `y`{.Agda} 都等于 `Sat B (toB ψ)`{.Agda}。
<!--ja-->
**補題** (`unique`{.Agda}) 同じ `x`{.Agda} について、`x`{.Agda} とともにグラフ `satGraph B`{.Agda} を満たす任意の `y`{.Agda} は `Sat B (toB ψ)`{.Agda} に等しい。
<!--/-->

```agda
    unique : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) → x .fst ≡ (keyʟ (toB ψ)) .fst
           → (y : S) → ⟨ (y ∷ x ∷ []) ⊨̃ satGraph B ⟩♯ → y ≡ Sat B (toB ψ)
```

<!--en-->
**Proof** The goal is an equality in `S`{.Agda}, which `Σ≡Prop`{.Agda} reduces to the underlying sets, since constructibility is a proposition. That equality of hierarchy sets is a null proposition, so `recPath`{.Agda} eliminates the sheaf existential given by `graph-out`{.Agda}.
<!--zh-->
**证明** 目标是 `S`{.Agda} 中的等式，由于可构造性是命题，`Σ≡Prop`{.Agda} 把它化归为[底层]{.gloss}集合的等式。这是[层级]{.term-ref #hierarchy}集合之间的等式，属于零化命题，所以 `recPath`{.Agda} 消去由 `graph-out`{.Agda} 给出的层化存在量化。
<!--ja-->
**証明** ゴールは `S`{.Agda} の等式であり、構成可能性が命題であるため、`Σ≡Prop`{.Agda} がこれを基礎となる集合の等式に帰着させる。それは階層の集合の間の等式で零化命題なので、`recPath`{.Agda} が `graph-out`{.Agda} の与える層化存在量化を除去する。
<!--/-->

```agda
    unique {n} ψ x k y hy = Σ≡Prop (λ v → (isL v) .snd)
      (recPath (y .fst) ((Sat B (toB ψ)) .fst)
        (λ { (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) →
```

<!--en-->
For a witness, the table that it carries satisfies the specification and its key set is closed. The theorem `SatSoundC.pinned`{.Agda} then says that the table records `Sat B (toB ψ)`{.Agda} at the key of `ψ`{.Agda}, so `y`{.Agda} and `Sat B (toB ψ)`{.Agda} have the same underlying set. It needs the key in the key set: the entry of `x`{.Agda} is in the table, and `domAt-out`{.Agda} puts `x`{.Agda} in the key set.
<!--zh-->
对一个见证，它携带的表满足规格，它的键集封闭。于是 `SatSoundC.pinned`{.Agda} 说明该表在 `ψ`{.Agda} 的键处记录的是 `Sat B (toB ψ)`{.Agda}，所以 `y`{.Agda} 与 `Sat B (toB ψ)`{.Agda} 有相同的[底层]{.gloss}集合。它需要该键属于键集：`x`{.Agda} 的条目在表中，`domAt-out`{.Agda} 把 `x`{.Agda} 放入键集。
<!--ja-->
証人については、それが運ぶ表は仕様を満たし、その鍵集合は閉じている。すると `SatSoundC.pinned`{.Agda} により、その表は `ψ`{.Agda} の鍵で `Sat B (toB ψ)`{.Agda} を記録するので、`y`{.Agda} と `Sat B (toB ψ)`{.Agda} は基礎となる集合が等しい。そのためには鍵が鍵集合に属する必要がある。`x`{.Agda} の項目は表にあり、`domAt-out`{.Agda} が `x`{.Agda} を鍵集合に入れる。
<!--/-->

```agda
          SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b (y ∷ x ∷ [])) B eb tg hE hc h12
            ψ (subst (λ u → u ∈ᵗ C .fst) (k ∙ sym (keyBridge' B ψ))
                 (domAt-out Ti Ci (ev ν E C T b (y ∷ x ∷ [])) hd x y ha)) y
```

<!--en-->
The last argument is the entry itself. In both places, the equation of `x`{.Agda} with the key is converted between the two codings by the bridge `keyBridge'`{.Agda}.
<!--zh-->
最后一个参数就是这个条目本身。在两处，`x`{.Agda} 与键的等式都由桥 `keyBridge'`{.Agda} 在两种编码之间转换。
<!--ja-->
最後の引数は項目そのものである。どちらの箇所でも、`x`{.Agda} と鍵の等式は橋 `keyBridge'`{.Agda} で二つの符号化の間を変換する。
<!--/-->

```agda
            (subst (λ u → pr u (y .fst) ∈ᵗ T .fst) (k ∙ sym (keyBridge' B ψ)) ha) })
        (graph-out B x y hy))
```

<!--en-->
## Recursion on all codes

The recursion `satRec`{.Agda} takes the set `AllCodes B`{.Agda} as its domain and `satGraph B`{.Agda} as its graph. Its functionality is the contractibility of the values at a member `x`{.Agda} of the domain. By `mereFunct`{.Agda} it is enough to produce a unique value under the sheaf existential. A member of `AllCodes B`{.Agda} is, by `AllCodes-out`{.Agda}, the key of some formula `ψ`{.Agda} under the sheaf existential. For that formula the value is `Sat B (toB ψ)`{.Agda}, with existence and uniqueness given by the two lemmas above.
<!--zh-->
## 全部码上的递归

递归 `satRec`{.Agda} 以集合 `AllCodes B`{.Agda} 为定义域，以 `satGraph B`{.Agda} 为图。它的函数性是定义域的成员 `x`{.Agda} 处取值的可缩性。由 `mereFunct`{.Agda}，只需在层化存在量化之下给出唯一的取值。由 `AllCodes-out`{.Agda}，`AllCodes B`{.Agda} 的成员在层化存在量化之下是某条公式 `ψ`{.Agda} 的键。对这条公式，取值是 `Sat B (toB ψ)`{.Agda}，存在性与唯一性由上面两个引理给出。
<!--ja-->
## すべての符号上の再帰

再帰 `satRec`{.Agda} は、集合 `AllCodes B`{.Agda} を定義域とし、`satGraph B`{.Agda} をグラフとする。その関数性は、定義域の要素 `x`{.Agda} での値の可縮性である。`mereFunct`{.Agda} により、層化存在量化の下で一意な値を与えれば十分である。`AllCodes-out`{.Agda} により、`AllCodes B`{.Agda} の要素は、層化存在量化の下で、ある論理式 `ψ`{.Agda} の鍵である。その論理式について、値は `Sat B (toB ψ)`{.Agda} であり、存在と一意性は上の二つの補題が与える。
<!--/-->

<!--en-->
**Construction** (`satRec`{.Agda}) The domain and graph are the two fields given directly, and the functionality is built as described above.
<!--zh-->
**构造** (`satRec`{.Agda}) 定义域与图是直接给出的两个字段，函数性如上所述地构造。
<!--ja-->
**構成** (`satRec`{.Agda}) 定義域とグラフは直接与える二つのフィールドであり、関数性は上に述べたように構成する。
<!--/-->

```agda
  satRec : Recursion
  Recursion.dom satRec = AllCodes B
  Recursion.graph satRec = satGraph B
```

<!--en-->
The field `Recursion.funct`{.Agda} of the recursion is given by the following clause. In it, the value at the member comes from `map♯`{.Agda} over the formula that `AllCodes-out`{.Agda} provides.
<!--zh-->
递归的字段 `Recursion.funct`{.Agda} 由下面的子句给出。其中成员处的取值来自对 `AllCodes-out`{.Agda} 所给公式的 `map♯`{.Agda}。
<!--ja-->
再帰のフィールド `Recursion.funct`{.Agda} は次の節で与える。ここで、要素での値は、`AllCodes-out`{.Agda} が与える論理式についての `map♯`{.Agda} から得られる。
<!--/-->

```agda
  Recursion.funct satRec x x∈ = mereFunct (satGraph B) x
    (map♯
      (λ { (n , ψ , q) → Sat B (toB ψ)
```

<!--en-->
For the code of `ψ`{.Agda}, the value is `Sat B (toB ψ)`{.Agda}: `exists`{.Agda} shows that the graph relates it to `x`{.Agda}, and `unique`{.Agda} shows that every value related to `x`{.Agda} equals it. Together they are the unique existence that `mereFunct`{.Agda} turns into contractibility of the values at `x`{.Agda}.
<!--zh-->
对 `ψ`{.Agda} 的码，取值是 `Sat B (toB ψ)`{.Agda}：`exists`{.Agda} 表明图把它与 `x`{.Agda} 相联系，`unique`{.Agda} 表明每个与 `x`{.Agda} 相联系的值都等于它。二者合起来就是唯一存在性，`mereFunct`{.Agda} 把它变成 `x`{.Agda} 处取值的可缩性。
<!--ja-->
`ψ`{.Agda} の符号に対して、値は `Sat B (toB ψ)`{.Agda} である。`exists`{.Agda} はグラフがそれを `x`{.Agda} と結ぶことを示し、`unique`{.Agda} は `x`{.Agda} と結ばれるどの値もそれに等しいことを示す。両者を合わせたものが一意存在であり、`mereFunct`{.Agda} がそれを `x`{.Agda} での値の可縮性に変える。
<!--/-->

```agda
         , ( exists ψ x (q ∙ keyBridge' B ψ)
           , unique ψ x (q ∙ keyBridge' B ψ) ) })
      (AllCodes-out B x x∈))
```

<!--en-->
**Construction** (`Table`{.Agda}) The module `Of satRec`{.Agda} supplies the set `Table.table`{.Agda} of values, the value function `Table.val`{.Agda} and its uniqueness principle `Table.val-uniq`{.Agda}. We open it under the name `Table`{.Agda}.
<!--zh-->
**构造** (`Table`{.Agda}) 模块 `Of satRec`{.Agda} 提供取值的集合 `Table.table`{.Agda}、取值函数 `Table.val`{.Agda} 及其唯一性原理 `Table.val-uniq`{.Agda}。我们把它以 `Table`{.Agda} 之名打开。
<!--ja-->
**構成** (`Table`{.Agda}) モジュール `Of satRec`{.Agda} は、値の集合 `Table.table`{.Agda}、値の関数 `Table.val`{.Agda}、その一意性原理 `Table.val-uniq`{.Agda} を与える。これを `Table`{.Agda} という名前で開く。
<!--/-->

```agda
  module Table = Of satRec
```

<!--en-->
## Identifying each recursive value

The value function is defined from a contractibility, so it computes nothing by itself. Two theorems connect it to satisfaction. The first compares it with the recursion that defines `Sat`{.Agda}. The second compares it with the satisfaction relation of the structure on the members of the carrier.
<!--zh-->
## 确认每个递归取值

取值函数由可缩性定义，所以它自己不计算出任何东西。有两个定理把它与满足关系联系起来：第一个把它与定义 `Sat`{.Agda} 的递归作比较，第二个把它与载体成员所成结构上的满足关系作比较。
<!--ja-->
## 再帰の各値の同定

値の関数は可縮性から定義されるので、それ自身は何も計算しない。二つの定理がこれを充足関係に結びつける。第一は `Sat`{.Agda} を定義する再帰との比較であり、第二は台の要素からなる構造での充足関係との比較である。
<!--/-->

<!--en-->
**Theorem** (`val-at`{.Agda}) The value of the recursion at a member `x`{.Agda} of `AllCodes B`{.Agda} that is the key of a formula `ψ`{.Agda} is `Sat B (toB ψ)`{.Agda}. The statement takes the member as a variable with an equation to its key, not the key itself, so that the construction of the key stays out of the goal.
<!--zh-->
**定理** (`val-at`{.Agda}) 递归在 `AllCodes B`{.Agda} 的成员 `x`{.Agda} 处的取值，当 `x`{.Agda} 是公式 `ψ`{.Agda} 的键时，是 `Sat B (toB ψ)`{.Agda}。这一陈述把成员取作变元，并附一个与其键的等式，而不是直接写出键，使键的构造留在目标之外。
<!--ja-->
**定理** (`val-at`{.Agda}) `AllCodes B`{.Agda} の要素 `x`{.Agda} が論理式 `ψ`{.Agda} の鍵であるとき、再帰の `x`{.Agda} での値は `Sat B (toB ψ)`{.Agda} である。主張は、鍵そのものではなく、要素を変数としてとり、その鍵との等式を添えるので、鍵の構成はゴールの外に残る。
<!--/-->

```agda
  val-at : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes B ⟩♯)
         → x .fst ≡ (keyS B ψ) .fst
         → Table.val x x∈ ≡ Sat B (toB ψ)
```

<!--en-->
**Proof** The lemma `exists`{.Agda} shows that `Sat B (toB ψ)`{.Agda} satisfies the graph at `x`{.Agda}. The principle `Table.val-uniq`{.Agda} says that any such value equals the value of the recursion.
<!--zh-->
**证明** 引理 `exists`{.Agda} 表明 `Sat B (toB ψ)`{.Agda} 在 `x`{.Agda} 处满足图。原理 `Table.val-uniq`{.Agda} 说明任何这样的取值都等于递归的取值。
<!--ja-->
**証明** 補題 `exists`{.Agda} は、`Sat B (toB ψ)`{.Agda} が `x`{.Agda} でグラフを満たすことを示す。原理 `Table.val-uniq`{.Agda} は、そのような値がどれも再帰の値に等しいと述べる。
<!--/-->

```agda
  val-at ψ x x∈ q =
    Table.val-uniq x x∈ (Sat B (toB ψ)) (exists ψ x (q ∙ keyBridge' B ψ))
```

</div>
</details>

<!--en-->
The second theorem lives at a single carrier `A`{.Agda}, which is both the alphabet of the codes and the set over which the environments range. A formula whose constants are members of `A`{.Agda} can be read in the structure whose elements are the members of `A`{.Agda}, and the module `DA`{.Agda} is that structure, with the satisfaction `_⊨ᵐ_`{.Agda}.
<!--zh-->
第二个定理处于单一的载体 `A`{.Agda} 上，它既是码的字母表，又是环境所取值的集合。常元为 `A`{.Agda} 的成员的公式，可以在以 `A`{.Agda} 的成员为元素的结构中读取，模块 `DA`{.Agda} 就是这一结构，其上的满足关系为 `_⊨ᵐ_`{.Agda}。
<!--ja-->
第二の定理は単一の台 `A`{.Agda} の上にあり、それは符号のアルファベットであると同時に、環境が値をとる集合でもある。定数が `A`{.Agda} の要素である論理式は、`A`{.Agda} の要素を要素とする構造で読める。モジュール `DA`{.Agda} はその構造であり、充足関係 `_⊨ᵐ_`{.Agda} をもつ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`DA`{.Agda}) The module `DefOf`{.Agda} at the underlying set of `A`{.Agda} gives the inner structure, whose carrier `DA.SM`{.Agda} consists of the members of `A`{.Agda}.
<!--zh-->
**构造** (`DA`{.Agda}) 模块 `DefOf`{.Agda} 在 `A`{.Agda} 的[底层]{.gloss}集合处给出内部结构，其载体 `DA.SM`{.Agda} 由 `A`{.Agda} 的成员组成。
<!--ja-->
**構成** (`DA`{.Agda}) 部分集合 `A`{.Agda} の基礎となる集合での `DefOf`{.Agda} が内部の構造を与え、その台 `DA.SM`{.Agda} は `A`{.Agda} の要素からなる。
<!--/-->

```agda
  module DA = DefOf (A .fst)
  open DA using ( _⊨ᵐ_ )
```

<!--en-->
**Theorem** (`val-sat`{.Agda}) Let `x`{.Agda} be a member of `AllCodes A`{.Agda} that is the key of a formula `ψ`{.Agda}, let `δ`{.Agda} be an assignment of members of `A`{.Agda} to the free variables of `ψ`{.Agda}, and let `z`{.Agda} be the coded environment of `δ`{.Agda}. Then the truth value of "`z`{.Agda} belongs to the value of the recursion at `x`{.Agda}" equals the truth value of "`δ`{.Agda} satisfies `ψ`{.Agda} in the structure of `A`{.Agda}".
<!--zh-->
**定理** (`val-sat`{.Agda}) 设 `x`{.Agda} 是 `AllCodes A`{.Agda} 的成员，且是公式 `ψ`{.Agda} 的键；设 `δ`{.Agda} 把 `A`{.Agda} 的成员指派给 `ψ`{.Agda} 的自由变元，`z`{.Agda} 是 `δ`{.Agda} 的编码环境。那么「`z`{.Agda} 属于递归在 `x`{.Agda} 处的取值」这一真值，等于「`δ`{.Agda} 在 `A`{.Agda} 的结构中满足 `ψ`{.Agda}」这一真值。
<!--ja-->
**定理** (`val-sat`{.Agda}) `x`{.Agda} を `AllCodes A`{.Agda} の要素で論理式 `ψ`{.Agda} の鍵であるものとし、`δ`{.Agda} を `ψ`{.Agda} の自由変数への `A`{.Agda} の要素の割当て、`z`{.Agda} を `δ`{.Agda} の符号化された環境とする。このとき、「`z`{.Agda} が再帰の `x`{.Agda} での値に属する」という真理値は、「`δ`{.Agda} が `A`{.Agda} の構造で `ψ`{.Agda} を充足する」という真理値に等しい。
<!--/-->

```agda
  val-sat : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            (x : S) (x∈ : ⟨ x ∈ˢ AllCodes A ⟩♯) → x .fst ≡ (keyS A ψ) .fst
          → (δ : Vec DA.SM n) (z : S) → z .fst ≡ envGraph A δ
          → (z ∈ˢ Table.val A A x x∈) ≡ (δ ⊨ᵐ ψ)
```

<!--en-->
**Proof** The equation is a chain of three steps. First `val-at`{.Agda} replaces the recursive value by `Sat A`{.Agda} of the translated formula, where `mapFo-comp`{.Agda} identifies the two ways of translating the constants of `ψ`{.Agda}. Then `Sat-spec`{.Agda} turns membership of the coded environment in this set into satisfaction of `mapFo DA.ι ψ`{.Agda} in the inner structure. Finally `⊨-map`{.Agda} removes the relabelling `DA.ι`{.Agda}, which leaves satisfaction of `ψ`{.Agda} itself.
<!--zh-->
**证明** 这个等式是三步的链。首先 `val-at`{.Agda} 把递归取值换成翻译后的公式的 `Sat A`{.Agda}，其中 `mapFo-comp`{.Agda} 把翻译 `ψ`{.Agda} 的常元的两种方式等同起来。然后 `Sat-spec`{.Agda} 把编码环境属于这个集合，变成 `mapFo DA.ι ψ`{.Agda} 在内部结构中的满足。最后 `⊨-map`{.Agda} 去掉改名 `DA.ι`{.Agda}，剩下的就是 `ψ`{.Agda} 本身的满足。
<!--ja-->
**証明** この等式は三段の連鎖である。まず `val-at`{.Agda} が再帰の値を、翻訳した論理式の `Sat A`{.Agda} に置き換える。このとき `mapFo-comp`{.Agda} が、`ψ`{.Agda} の定数を翻訳する二通りの方法を同一視する。次に `Sat-spec`{.Agda} が、符号化された環境がこの集合に属することを、内部の構造での `mapFo DA.ι ψ`{.Agda} の充足に変える。最後に `⊨-map`{.Agda} が改名 `DA.ι`{.Agda} を取り除き、`ψ`{.Agda} 自身の充足が残る。
<!--/-->

```agda
  val-sat ψ x x∈ q δ z qz =
      cong (z ∈ˢ_)
        (val-at A A ψ x x∈ q ∙ cong (Sat A) (sym (mapFo-comp DA.ι (intoL A) ψ)))
    ∙ Sat-spec A (mapFo DA.ι ψ) δ z qz
    ∙ ⊨-map DA.𝒮M (sheafTruth _) DA.ι id ψ δ
```

</div>
</details>

<!--en-->
## Recap

The graph `satGraph B`{.Agda} has exactly one value at the key of each formula, so it defines the recursion `satRec`{.Agda} over all codes, and its values do not depend on which formula a code came from. The theorem `val-at`{.Agda} identifies the value at a key with `Sat`{.Agda}, and `val-sat`{.Agda} identifies membership in it with satisfaction in the structure of the carrier. In particular, for a formula with one free variable the value is the set of coded environments that satisfy it. The next chapter reads this value as the definable subset that a code defines.
<!--zh-->
## 小结

图 `satGraph B`{.Agda} 在每条公式的键处恰有一个取值，所以它定义了全部码上的递归 `satRec`{.Agda}，其取值与一个码来自哪条公式无关。定理 `val-at`{.Agda} 把键处的取值等同于 `Sat`{.Agda}，`val-sat`{.Agda} 则把属于该取值等同于载体结构中的满足关系。特别地，对只有一个自由变元的公式，该取值是满足它的编码环境所成的集合。下一章把这个取值读作一个码所定义的可定义子集。
<!--ja-->
## まとめ

グラフ `satGraph B`{.Agda} は各論理式の鍵でちょうど一つの値をもつので、すべての符号上の再帰 `satRec`{.Agda} を定め、その値は符号がどの論理式に由来するかによらない。定理 `val-at`{.Agda} は鍵での値を `Sat`{.Agda} と同一視し、`val-sat`{.Agda} はそれへの所属を台の構造での充足と同一視する。特に自由変数が一つの論理式については、その値は論理式を満たす符号化された環境の集合である。次章は、この値を符号が定義する定義可能部分集合として読む。
<!--/-->
