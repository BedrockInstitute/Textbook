{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.AxiomSyntax where

open import Base.Prelude
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo )

PureFormula : ℕ → Type
PureFormula = Formula ⊥₀

Sentence : Type
Sentence = PureFormula zero

iff : ∀ {ℓc} {K : Type ℓc} {n} → Formula K n → Formula K n → Formula K n
iff φ ψ = (φ ⇒̇ ψ) ∧̇ (ψ ⇒̇ φ)

emptyAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Formula K n
emptyAt e = ∀̇ ((var zero ∈̇ var (suc e)) ⇒̇ ⊥̇)

successorAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Fin n → Formula K n
successorAt x s = ∀̇ (iff (var zero ∈̇ var (suc s))
  ((var zero ∈̇ var (suc x)) ∨̇ (var zero ≐ var (suc x))))

inductiveAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Formula K n
inductiveAt I = (∃̇ ((var zero ∈̇ var (suc I)) ∧̇ emptyAt zero))
  ∧̇ (∀̇∈ (var I) (∃̇ ((var zero ∈̇ var (suc (suc I))) ∧̇ successorAt (suc zero) zero)))

nonemptyAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Formula K n
nonemptyAt A = ∀̇∈ (var A) (∃̇ (var zero ∈̇ var (suc zero)))

disjointAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Formula K n
disjointAt A = ∀̇∈ (var A) (∀̇∈ (var (suc A)) (∀̇
  ((var zero ∈̇ var (suc (suc zero))) ⇒̇
    ((var zero ∈̇ var (suc zero)) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero))))))

transversalAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Fin n → Formula K n
transversalAt A C = ∀̇∈ (var A) (∃̇
  (((var zero ∈̇ var (suc (suc C))) ∧̇ (var zero ∈̇ var (suc zero))) ∧̇
    ∀̇ (((var zero ∈̇ var (suc (suc (suc C)))) ∧̇
      (var zero ∈̇ var (suc (suc zero)))) ⇒̇ (var zero ≐ var (suc zero)))))

infinitySentence : ∀ {ℓc} {K : Type ℓc} → Formula K zero
infinitySentence = ∃̇ (inductiveAt zero)

choiceSentence : ∀ {ℓc} {K : Type ℓc} → Formula K zero
choiceSentence = ∀̇ (nonemptyAt zero ⇒̇
  (disjointAt zero ⇒̇ ∃̇ transversalAt (suc zero) zero))

private
  i₀ i₁ i₂ : Fin 3
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)

  j₀ j₁ j₂ j₃ : Fin 4
  j₀ = zero
  j₁ = suc zero
  j₂ = suc (suc zero)
  j₃ = suc (suc (suc zero))

extensionalitySentence : Sentence
extensionalitySentence = ∀̇ (∀̇ ((∀̇ (iff (var i₀ ∈̇ var i₂) (var i₀ ∈̇ var i₁)))
  ⇒̇ (var (suc zero) ≐ var zero)))

emptySentence : Sentence
emptySentence = ∃̇ (emptyAt zero)

pairingSentence : Sentence
pairingSentence = ∀̇ (∀̇ (∃̇ (∀̇ (iff (var j₀ ∈̇ var j₁)
  ((var j₀ ≐ var j₃) ∨̇ (var j₀ ≐ var j₂))))))

unionSentence : Sentence
unionSentence = ∀̇ (∃̇ (∀̇ (iff (var i₀ ∈̇ var i₁)
  (∃̇ ((var j₀ ∈̇ var j₃) ∧̇ (var j₁ ∈̇ var j₀))))))

powerSentence : Sentence
powerSentence = ∀̇ (∃̇ (∀̇ (iff (var i₀ ∈̇ var i₁)
  (∀̇∈ (var i₀) (var j₀ ∈̇ var j₃)))))

minimumAt : ∀ {ℓc} {K : Type ℓc} {n} → Fin n → Fin n → Formula K n
minimumAt D x = (var x ∈̇ var D) ∧̇
  (∀̇ ((var zero ∈̇ var (suc D)) ⇒̇ ((var zero ∈̇ var (suc x)) ⇒̇ ⊥̇)))

foundationSentence : Sentence
foundationSentence = ∀̇ ((∃̇ (var zero ∈̇ var (suc zero))) ⇒̇
  ∃̇ minimumAt (suc zero) zero)

close : ∀ {n} → PureFormula n → Sentence
close {zero} φ = φ
close {suc n} φ = close (∀̇ φ)

unaryUnderTwo : ∀ {n} → Fin (suc n) → Fin (3 + n)
unaryUnderTwo zero = zero
unaryUnderTwo (suc i) = suc (suc (suc i))

binaryUnderOne : ∀ {n} → Fin (2 + n) → Fin (3 + n)
binaryUnderOne zero = zero
binaryUnderOne (suc zero) = suc zero
binaryUnderOne (suc (suc i)) = suc (suc (suc i))

binaryUnderTwo : ∀ {n} → Fin (2 + n) → Fin (4 + n)
binaryUnderTwo zero = zero
binaryUnderTwo (suc zero) = suc zero
binaryUnderTwo (suc (suc i)) = suc (suc (suc (suc i)))

separationCore : ∀ {n} → PureFormula (suc n) → PureFormula n
separationCore φ = ∀̇ (∃̇ (∀̇ (iff (var zero ∈̇ var (suc zero))
  ((var zero ∈̇ var (suc (suc zero))) ∧̇ renameFo unaryUnderTwo φ))))

collectionCore : ∀ {n} → PureFormula (2 + n) → PureFormula n
collectionCore φ = ∀̇ ((∀̇∈ (var zero) (∃̇ (renameFo binaryUnderOne φ)))
  ⇒̇ ∃̇ (∀̇∈ (var (suc zero)) (∃̇
    ((var zero ∈̇ var (suc (suc zero))) ∧̇ renameFo binaryUnderTwo φ))))

firstOutput : ∀ {n} → Fin (2 + n) → Fin (3 + n)
firstOutput zero = suc zero
firstOutput (suc zero) = suc (suc zero)
firstOutput (suc (suc i)) = suc (suc (suc i))

secondOutput : ∀ {n} → Fin (2 + n) → Fin (3 + n)
secondOutput zero = zero
secondOutput (suc zero) = suc (suc zero)
secondOutput (suc (suc i)) = suc (suc (suc i))

imageBody : ∀ {n} → Fin (2 + n) → Fin (4 + n)
imageBody zero = suc zero
imageBody (suc zero) = zero
imageBody (suc (suc i)) = suc (suc (suc (suc i)))

replacementCore : ∀ {n} → PureFormula (2 + n) → PureFormula n
replacementCore φ =
  (∀̇ (∀̇ (∀̇ ((renameFo firstOutput φ ∧̇ renameFo secondOutput φ)
    ⇒̇ (var (suc zero) ≐ var zero)))))
  ⇒̇ (∀̇ (∃̇ (∀̇ (iff (var zero ∈̇ var (suc zero))
    (∃̇∈ (var (suc (suc zero))) (renameFo imageBody φ))))))

data ZFAxiom : Type where
  extensionality empty pairing union power infinity foundation : ZFAxiom
  separation : (n : ℕ) → PureFormula (suc n) → ZFAxiom
  collection : (n : ℕ) → PureFormula (2 + n) → ZFAxiom
  replacement : (n : ℕ) → PureFormula (2 + n) → ZFAxiom

zfSentence : ZFAxiom → Sentence
zfSentence extensionality = extensionalitySentence
zfSentence empty = emptySentence
zfSentence pairing = pairingSentence
zfSentence union = unionSentence
zfSentence power = powerSentence
zfSentence infinity = infinitySentence
zfSentence foundation = foundationSentence
zfSentence (separation n φ) = close (separationCore φ)
zfSentence (collection n φ) = close (collectionCore φ)
zfSentence (replacement n φ) = close (replacementCore φ)

data ZFCAxiom : Type where
  zf : ZFAxiom → ZFCAxiom
  choice : ZFCAxiom

zfcSentence : ZFCAxiom → Sentence
zfcSentence (zf axiom) = zfSentence axiom
zfcSentence choice = choiceSentence
