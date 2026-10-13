{-# OPTIONS --cubical --safe #-}
-- The standalone V𝔅 prototype (2026-10-06), kept for the findings it records
-- beyond the book: V𝔅 ⊨ classical ZF + Collection from a single two-level
-- Ω-resizing (Model, Collection), the least ordinal of a ¬¬-inhabited null class
-- as data (Ordinal.LeastOrd), the rank and the stages by HIT recursion
-- (Recursion), and the accessibility results of AccSpike (host well-foundedness
-- of ∈ is equivalent to the ¬¬-stability of Acc). The other modules are its
-- dependencies; the book now teaches their content (see ../../README.md).
-- Depends only on cubical 0.9, except Semantics, which reuses FOL.Syntax.
module Everything where

import Null
import VB
import VBExt
import Resizing
import Logic
import Universe
import Presentation
import Constructions
import Recursion
import Ordinal
import Collection
import Semantics
import Model
import Sharp
import USheaf
import AccSpike
import AccFusion
import AccFusionV
import AccFusionRank
