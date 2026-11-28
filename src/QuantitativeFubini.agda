{-# OPTIONS --cubical --safe #-}
module QuantitativeFubini where

-- This conservative entry point exposes the completed quantitative layer.
-- The higher-fibration composition is deliberately NOT an import here.
open import FiniteSetGroupoidFubini using
  (total-pi-finite; fubini-rhs; FiniteSetFubiniStatement) public
open import FiniteSetComponentOrbits using
  (orbit-set≃truncated-projection-fiber) public
open import FiberStabilizerLoops using
  (fiber-stabilizer≃loops) public
open import FiniteSetFubiniMass using
  (finite-set-fubini; finite-set-groupoid-fubini) public
open import LoopLiftCounting using
  (loop-lift-cardinal-sum) public
open import LoopMassReduction using
  (actual-loop-mass-from-fubini) public
open import LocalWeightArithmetic using
  (intrinsic-point-weight-from-loop-mass) public
open import WeightAssembly using
  (LocalPointWeightLaw; assemble-from-point-weights; finish-from-point-weights) public
