{-# OPTIONS --cubical --safe #-}
module HigherFibration2 where

-- The previous accepted higher entry point is preserved unchanged.
-- New theorems classify actual total-space components and prove choice-free
-- weighted orbit mass. The intrinsic local π2/π1 fibration comparison is OPEN.
open import HigherFibration public
open import BaseFiberComponents public using
  (component-inclusion; base-fiber-reaches-components)
open import ComponentOrbits public using (component-orbit-equiv)
open import MonodromyAction public using
  (fundamental-group; component-action; fundamental-group-finite;
   component-action-preserves-weight; monodromy-orbits-finite)
open import FiniteTotalComponents public using
  (total-components-equiv-monodromy-orbits; total-components-finite)
open import WeightedFiniteFubini public using (finite-fubini)
open import WeightedSumLaws public using (qsum-scale; qsum-constant; ratio-scale)
open import WeightedOrbitMass public using
  (weighted-orbit-mass; invariant-weighted-orbit-mass)
-- MonodromyMass.agda is a separately local-checked specialization; its
-- hosted replay exceeds the command limit, so this hosted entry omits it.
open import MonodromyChecks public using
  (higher-fundamental-group-count; higher-monodromy-orbit-count)
open import TotalComponentChecks public using
  (higher-total-component-count; higher-path-total-component-count)
open import WeightedOrbitChecks public using (mixed-weighted-mass)
