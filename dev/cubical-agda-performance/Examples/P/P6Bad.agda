{-# OPTIONS --safe --cubical --guardedness #-}
-- P-6, bad: a statement that reads its argument only through the first
-- projection is transported along a path of the whole pair, built with
-- `ΣPathP` from the tree path and a dependent path in the computing family.
module Examples.P.P6Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

size : ℕ
size = 18

isPropFam : (t : Tree) → isProp (Fam t)
isPropFam leaf       = isPropUnit
isPropFam (node l r) = isProp× (isPropFam l) (isPropFam r)

Stmt : Σ Tree Fam → Type
Stmt δ = mirror (mirror (fst δ)) ≡ fst δ

module _ (v : Fam (full size)) (v′ : Fam (full′ size)) (s : Stmt (full size , v)) where
  famPath : PathP (λ i → Fam (full≡full′ size i)) v v′
  famPath = isProp→PathP (λ i → isPropFam (full≡full′ size i)) v v′

  moved : Stmt (full′ size , v′)
  moved = subst {A = Σ Tree Fam} {x = full size , v} {y = full′ size , v′} Stmt
            (ΣPathP {A = λ _ → Tree} {B = λ i t → Fam t} {x = full size , v} {y = full′ size , v′}
              (full≡full′ size , famPath)) s
