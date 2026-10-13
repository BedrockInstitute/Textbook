{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- S-12, bad: a `where` local inside an opaque block has no type signature.
-- Agda never infers the type of an opaque definition, so the local becomes an
-- open metavariable. Agda 2.8.0 reports
--   warning: -W[no]MissingTypeSignatureForOpaque
--   Missing type signature for opaque definition l.
--   error: [UnsolvedConstraints] ... error: [UnsolvedMetaVariables]
-- In a large block the same omission can instead leave the checker working on
-- the unsolved constraints for a long time before it fails.
module Examples.S.S12Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree

opaque
  big : Tree
  big = node l l
    where
    l = full 3
