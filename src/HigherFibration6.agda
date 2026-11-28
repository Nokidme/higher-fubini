{-# OPTIONS --cubical --safe #-}
module HigherFibration6 where

-- This theorem inhabits the original research goal, not a reformulated
-- surrogate.  The total space is the actual dependent sum, and both
-- cardinalities retain their previously certified intrinsic definitions.
open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
import FibrationProblem as Original
open import OpaqueTotalFiniteness6 using (total-space-finite)
open import HigherFibrationFormula6 public using (higher-fibration-formula)

abstract
  higher-fibration-theorem : {ℓ : Level} {B : Type ℓ}
    (base-fin : PiFinite2 B) (b : B) (connected : isContr ST.∥ B ∥₂)
    (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
    → Original.FibrationConclusion base-fin b connected P fiber-fin
  higher-fibration-theorem base-fin b connected P fiber-fin =
    total-space-finite base-fin b connected P fiber-fin ,
    higher-fibration-formula base-fin b connected P fiber-fin
      (total-space-finite base-fin b connected P fiber-fin)
