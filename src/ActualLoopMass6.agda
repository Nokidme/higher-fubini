{-# OPTIONS --cubical --safe #-}
module ActualLoopMass6 where

open import Cubical.Foundations.Prelude
import Cubical.Data.Nat as Nat
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (identity-2-loop-count; identity-2-loop-count-positive)
import MonodromyAction as MA
import FiniteTransporters as FT
import RationalCounting as RC
open import HCardArbitraryTotalWitness using (literal-loop-lift-hcard-to-arbitrary-total)
open import LoopLiftMass6 using (literal-loop-lift-mass)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  abstract
    actual-loop-mass-for-arbitrary-witness :
      (total-fin : PiFiniteGroupoid (Path (Σ B P) (b , x) (b , x)))
      → hcard total-fin
        ≡ RC.r (Nat._·_
            (FT.stabilizer-count (MA.component-action P fiber-fin b)
              (MA.fundamental-group-finite P fiber-fin b base-fin)
              (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
            (loop-size (fiber-fin b) x))
            (identity-2-loop-count base-fin b)
            (identity-2-loop-count-positive base-fin b)
    actual-loop-mass-for-arbitrary-witness total-fin =
      sym (literal-loop-lift-hcard-to-arbitrary-total base-fin P fiber-fin b x total-fin)
      ∙ literal-loop-lift-mass base-fin P fiber-fin b x
