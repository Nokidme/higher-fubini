{-# OPTIONS --cubical --safe #-}
module HigherFibration3 where

-- Main result: actual PiFinite2 closure for a groupoid-valued family over a
-- pointed connected Pi-finite 2-type. The unrestricted cardinality equation
-- is still a remaining goal, not an axiom or an inhabitant of the old goal.
import HigherFibration2
open import TotalPiFinite2 using
  (total-space-is2Groupoid; total-loop-components-finite;
   total-loop-groupoid-finite; total-pi-finite2)
open import LocalExactSequence using
  (vertical-loop-inclusion; local-connecting-map; local-connecting-fiber;
   exact-at-fiber-loops; exact-at-total-loops)
open import FibrationReduction using
  (constructed-total-finite; RemainingCardinalityIdentity;
   finish-fibration; original-goal≃remaining-cardinality)
open import TotalFinitenessChecks using
  (higher-bool-total-finite; higher-bool-total-has-two-components;
   higher-path-total-finite; higher-path-total-cardinality-one)

-- Additional projected-image/stabilizer and nontrivial C2 monodromy checks
-- are isolated in LoopImageExtras. Their hosted replay has not yet succeeded.
