<!--en-->
Only the quantifiers remain. A quantifier of `𝒮₂`{.Agda} ranges over the whole carrier of `𝒮₂`{.Agda}, whereas its translation ranges only over the images of elements of `𝒮₁`{.Agda}. The two ranges give the same truth value as soon as every element of `𝒮₂`{.Agda} is an image. The null propositions allow a weaker hypothesis: each element `y`{.Agda} needs only a preimage under the sheaf existential, `∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ]`{.Agda}. The proofs below use the action `act`{.Agda} and the obligation `Obligation`{.Agda} of this morphism, and one computation on environments: applying `g`{.Agda} after extending an environment by `x`{.Agda} is extending the image environment by `g x`{.Agda}.
<!--zh-->
只剩下量词。`𝒮₂`{.Agda} 的量词遍历 `𝒮₂`{.Agda} 的整个载体，而它的翻译只遍历 `𝒮₁`{.Agda} 中元素的像。只要 `𝒮₂`{.Agda} 的每个元素都是像，两个范围就给出相同的真值。零化命题允许更弱的假设：每个元素 `y`{.Agda} 只需在层化存在量化的意义下有原像，即 `∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ]`{.Agda}。下面的证明使用这个态射的作用 `act`{.Agda} 与义务 `Obligation`{.Agda}，以及环境上的一个计算：先用 `x`{.Agda} 扩展环境再应用 `g`{.Agda}，等于用 `g x`{.Agda} 扩展像环境。
<!--ja-->
残るのは量化子だけである。`𝒮₂`{.Agda} の量化子は `𝒮₂`{.Agda} の台全体を動くが、その翻訳は `𝒮₁`{.Agda} の元の像だけを動く。`𝒮₂`{.Agda} のどの元も像であれば、二つの範囲は同じ真理値を与える。零化命題では仮定をもっと弱くできる。各元 `y`{.Agda} は、層化存在量化の意味で原像 `∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ]`{.Agda} をもてばよい。以下の証明は、この射の作用 `act`{.Agda} と義務 `Obligation`{.Agda}、そして環境についての一つの計算を使う。環境を `x`{.Agda} で拡張してから `g`{.Agda} を適用することは、像の環境を `g x`{.Agda} で拡張することである。
<!--/-->

```agda
    open Morphism morphism using ( act; Obligation )
    private
      cons-g : {n : ℕ} (x : S 𝒮₁) (ρ : Sem₁.Env n)
             → (λ i → g (Sem₁.cons x ρ i)) ≡ Sem₂.cons (g x) (λ i → g (ρ i))
      cons-g x ρ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
For the existential, the translated side implies the original one by sending a witness `x`{.Agda} to `g x`{.Agda}. Conversely, a witness `y`{.Agda} of `𝒮₂`{.Agda} has a preimage `x`{.Agda} under the sheaf existential, and the path `g x ≡ y`{.Agda} carries the evidence for `y`{.Agda} to evidence for `x`{.Agda}. Both directions work under the sheaf existential, by `bind♯`{.Agda} and `map♯`{.Agda}.
<!--zh-->
对存在量化，把见证 `x`{.Agda} 送到 `g x`{.Agda}，就得到从翻译一侧到原来一侧的蕴涵。反过来，`𝒮₂`{.Agda} 的见证 `y`{.Agda} 在层化存在量化的意义下有原像 `x`{.Agda}，路径 `g x ≡ y`{.Agda} 把关于 `y`{.Agda} 的证据搬成关于 `x`{.Agda} 的证据。两个方向都借助 `bind♯`{.Agda} 与 `map♯`{.Agda} 在层化存在量化之下进行。
<!--ja-->
存在量化については、証人 `x`{.Agda} を `g x`{.Agda} へ送れば、翻訳された側から元の側への含意が得られる。逆に、`𝒮₂`{.Agda} の証人 `y`{.Agda} は層化存在量化の意味で原像 `x`{.Agda} をもち、パス `g x ≡ y`{.Agda} が `y`{.Agda} についての証拠を `x`{.Agda} についての証拠へ運ぶ。どちらの向きも `bind♯`{.Agda} と `map♯`{.Agda} によって層化存在量化の下で行う。
<!--/-->

```agda
      ∃-commutes : ((y : S 𝒮₂) → ∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ])
                 → {n : ℕ} (a : Sem₂.Predicate (suc n)) → act (H₂.∃[ a ]) ≡ H₁.∃[ act a ]
      ∃-commutes s {n} a = funExt λ ρ → hProp♯≡ (fwd ρ) (bwd ρ)
        where
```

<!--en-->
In the forward direction the preimage is chosen inside `bind♯`{.Agda}, and the path `g x ≡ y`{.Agda} together with `cons-g`{.Agda} moves the evidence to the extended environment of `𝒮₁`{.Agda}.
<!--zh-->
在正方向上，原像在 `bind♯`{.Agda} 之内取出，路径 `g x ≡ y`{.Agda} 与 `cons-g`{.Agda} 一起把证据搬到 `𝒮₁`{.Agda} 的扩展环境上。
<!--ja-->
順方向では原像を `bind♯`{.Agda} の内側で取り出し、パス `g x ≡ y`{.Agda} と `cons-g`{.Agda} によって証拠を `𝒮₁`{.Agda} の拡張した環境へ移す。
<!--/-->

```agda
        fwd : (ρ : Sem₁.Env n) → ⟨ act (H₂.∃[ a ]) ρ ⟩♯ → ⟨ H₁.∃[ act a ] ρ ⟩♯
        fwd ρ h = bind♯ h λ w → map♯ (λ v → v .fst
          , subst (λ r → ⟨ a r ⟩♯)
              (cong (λ z → Sem₂.cons z (λ i → g (ρ i))) (sym (v .snd)) ∙ sym (cons-g (v .fst) ρ))
              (w .snd)) (s (w .fst))
```

<!--en-->
In the backward direction the witness is mapped by `g`{.Agda}, and `cons-g`{.Agda} alone moves the evidence.
<!--zh-->
在反方向上，见证经 `g`{.Agda} 映射，只用 `cons-g`{.Agda} 就能搬动证据。
<!--ja-->
逆方向では証人を `g`{.Agda} で写し、`cons-g`{.Agda} だけで証拠を移す。
<!--/-->

```agda
        bwd : (ρ : Sem₁.Env n) → ⟨ H₁.∃[ act a ] ρ ⟩♯ → ⟨ act (H₂.∃[ a ]) ρ ⟩♯
        bwd ρ = map♯ λ w → g (w .fst) , subst (λ r → ⟨ a r ⟩♯) (cons-g (w .fst) ρ) (w .snd)
```

<!--en-->
For the universal the roles are exchanged. The original side implies the translated one by instantiating at `g x`{.Agda}. Conversely, to prove the body at an element `y`{.Agda} of `𝒮₂`{.Agda}, take a preimage of `y`{.Agda} under the sheaf existential; the body is a null proposition, so `rec♯`{.Agda} may eliminate into it.
<!--zh-->
对全称量化，两者的角色互换。在 `g x`{.Agda} 处实例化，就得到从原来一侧到翻译一侧的蕴涵。反过来，要在 `𝒮₂`{.Agda} 的元素 `y`{.Agda} 处证明公式体，就取 `y`{.Agda} 在层化存在量化意义下的原像；公式体是零化命题，所以可以用 `rec♯`{.Agda} 消去到它。
<!--ja-->
全称量化では役割が入れ替わる。`g x`{.Agda} で実例化すれば、元の側から翻訳された側への含意が得られる。逆に、`𝒮₂`{.Agda} の元 `y`{.Agda} で本体を証明するには、層化存在量化の意味での `y`{.Agda} の原像をとる。本体は零化命題なので、`rec♯`{.Agda} でそこへ除去できる。
<!--/-->

```agda
      ∀-commutes : ((y : S 𝒮₂) → ∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ])
                 → {n : ℕ} (a : Sem₂.Predicate (suc n)) → act (H₂.∀[ a ]) ≡ H₁.∀[ act a ]
      ∀-commutes s {n} a = funExt λ ρ → hProp♯≡ (fwd ρ) (bwd ρ)
        where
```

<!--en-->
The forward direction instantiates the hypothesis at `g x`{.Agda} and moves the evidence back along `cons-g`{.Agda}.
<!--zh-->
正方向在 `g x`{.Agda} 处实例化假设，再沿 `cons-g`{.Agda} 把证据搬回。
<!--ja-->
順方向では仮定を `g x`{.Agda} で実例化し、`cons-g`{.Agda} に沿って証拠を戻す。
<!--/-->

```agda
        fwd : (ρ : Sem₁.Env n) → ⟨ act (H₂.∀[ a ]) ρ ⟩♯ → ⟨ H₁.∀[ act a ] ρ ⟩♯
        fwd ρ h x = subst (λ r → ⟨ a r ⟩♯) (sym (cons-g x ρ)) (h (g x))
```

<!--en-->
The backward direction is the one that uses the preimage: under `rec♯`{.Agda}, the evidence at the preimage `x`{.Agda} is carried along `cons-g`{.Agda} and the path `g x ≡ y`{.Agda}.
<!--zh-->
用到原像的是反方向：在 `rec♯`{.Agda} 之下，原像 `x`{.Agda} 处的证据沿 `cons-g`{.Agda} 与路径 `g x ≡ y`{.Agda} 搬到 `y`{.Agda} 处。
<!--ja-->
原像を使うのは逆方向である。`rec♯`{.Agda} の下で、原像 `x`{.Agda} での証拠を `cons-g`{.Agda} とパス `g x ≡ y`{.Agda} に沿って `y`{.Agda} へ運ぶ。
<!--/-->

```agda
        bwd : (ρ : Sem₁.Env n) → ⟨ H₁.∀[ act a ] ρ ⟩♯ → ⟨ act (H₂.∀[ a ]) ρ ⟩♯
        bwd ρ h y = rec♯ (a (Sem₂.cons y (λ i → g (ρ i))) .fst) (a (Sem₂.cons y (λ i → g (ρ i))) .snd)
          (λ v → subst (λ r → ⟨ a r ⟩♯)
            (cons-g (v .fst) ρ ∙ cong (λ z → Sem₂.cons z (λ i → g (ρ i))) (v .snd)) (h (v .fst)))
          (s y)
```

<!--en-->
**Lemma** (`surjective-obligation`{.Agda}) If every element of `𝒮₂`{.Agda} has a preimage under `g`{.Agda} in the sense of the sheaf existential, every formula meets its obligation along `morphism`{.Agda}. No Booleanness is needed on either side.
<!--zh-->
**引理** (`surjective-obligation`{.Agda}) 若 `𝒮₂`{.Agda} 的每个元素在层化存在量化的意义下都有 `g`{.Agda} 的原像，则每个公式沿 `morphism`{.Agda} 都满足其义务。两侧都不需要是布尔的。
<!--ja-->
**補題** (`surjective-obligation`{.Agda}) `𝒮₂`{.Agda} のどの元も層化存在量化の意味で `g`{.Agda} による原像をもつなら、どの論理式も `morphism`{.Agda} に沿った義務を満たす。どちらの側にもブール性は要らない。
<!--/-->

```agda
    surjective-obligation : ((y : S 𝒮₂) → ∥ Σ[ x ∶ S 𝒮₁ ] (g x ≡ y) ∥♯[ ℓ ])
                          → {n : ℕ} (φ : Formula K n) → Obligation φ
```

<!--en-->
**Proof** By induction on the formula. Atoms and falsity impose nothing, and a connective imposes the obligations of its parts.
<!--zh-->
**证明** 对公式归纳。原子与假不带来义务，联结词带来其各部分的义务。
<!--ja-->
**証明** 論理式についての帰納法による。原子と偽は何も課さず、結合子はその部分の義務を課す。
<!--/-->

```agda
    surjective-obligation s (t ∈̇ u) = tt*
    surjective-obligation s (t ≐ u) = tt*
    surjective-obligation s (φ ∧̇ ψ) = surjective-obligation s φ , surjective-obligation s ψ
    surjective-obligation s (φ ∨̇ ψ) = surjective-obligation s φ , surjective-obligation s ψ
    surjective-obligation s (φ ⇒̇ ψ) = surjective-obligation s φ , surjective-obligation s ψ
```

<!--en-->
At a quantifier node the required equation is `∃-commutes`{.Agda} or `∀-commutes`{.Agda}, applied to the interpretation of the body; for a bounded quantifier the body carries its guard.
<!--zh-->
在量词结点处，所需的等式就是对公式体的解释应用 `∃-commutes`{.Agda} 或 `∀-commutes`{.Agda}；对有界量词，公式体带着它的守卫。
<!--ja-->
量化子の節点で必要な等式は、本体の解釈に `∃-commutes`{.Agda} または `∀-commutes`{.Agda} を適用したものである。有界量化子では本体がガードを伴う。
<!--/-->

```agda
    surjective-obligation s ⊥̇ = tt*
    surjective-obligation s (∃̇ φ) = surjective-obligation s φ , ∃-commutes s H₂.⟦ φ ⟧
    surjective-obligation s (∀̇ φ) = surjective-obligation s φ , ∀-commutes s H₂.⟦ φ ⟧
    surjective-obligation s (∀̇∈ t φ) = surjective-obligation s φ , ∀-commutes s (H₂.bound t H₂.⇒ H₂.⟦ φ ⟧)
    surjective-obligation s (∃̇∈ t φ) = surjective-obligation s φ , ∃-commutes s (H₂.bound t H₂.∧ H₂.⟦ φ ⟧)
```

