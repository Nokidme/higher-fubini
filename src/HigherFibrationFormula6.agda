{-# OPTIONS --cubical --safe #-}
module HigherFibrationFormula6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import ActualLoopMass6 using (actual-loop-mass-for-arbitrary-witness)
open import GlobalArbitraryWitnessAssembly6 using (formula-from-supplied-loop-mass)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (b : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c)) where

  abstract
    higher-fibration-formula : (total-fin : PiFinite2 (Σ B P))
      → hcard2 total-fin ≡ hcard (fiber-fin b) · hcard2 base-fin
    higher-fibration-formula total-fin = formula-from-supplied-loop-mass
      base-fin b connected P fiber-fin total-fin
      (λ x → actual-loop-mass-for-arbitrary-witness base-fin P fiber-fin b x
        (PiFinite2.finite-loop-groupoids total-fin (b , x)))
