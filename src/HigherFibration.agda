{-# OPTIONS --cubical --safe #-}
module HigherFibration where

-- Finite 2-type fibration milestone. The arbitrary-family Fubini theorem
-- remains open: FibrationConclusion below is a goal TYPE, not a theorem.
-- Proven cases include the actual path family and contractible fibers.
open import Cubical.Foundations.Prelude public
open import Cubical.Data.Rationals.Base public using (ℚ)
open import TwoFinite public using (PiFinite2; piFinite2-isProp)
open import TwoCardinality public using
  (hcard2; point-weight2; hcard2-connected; hcard2-structure-independent;
   hcard2-equivalence-invariant)
open import LoopCardinality public using
  (double-loop-translation; loop-hcard-ratio)
open import PathFibration public using
  (PathTotal; path-total-finite; hcard2-contractible;
   loop-base-product; path-fibration-formula)
open import PathFamily public using
  (path-fiber-finite; path-family-conclusion)
open import ContractibleFibration public using
  (contractible-family-finite; contractible-family-formula)
open import LowerCompatibility public using
  (groupoid-as-two-finite; hcard2-extends-hcard1)
open import ComponentMonodromy public using
  (monodromy; monodromy-identity; monodromy-composition;
   monodromy-preserves-weight)
open import FibrationProblem public using
  (total-is2Groupoid; FibrationConclusion)
open import HigherC2 public using
  (K₂; base; K₂-finite; K₂-components-contractible)
open import HigherC2Checks public using
  (K₂-base-mass; K₂-loop-mass; K₂-total-mass;
   K₂-path-fibration; K₂-numerical-product)
