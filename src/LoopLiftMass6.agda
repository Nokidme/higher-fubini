{-# OPTIONS --cubical --safe #-}
module LoopLiftMass6 where

open import Cubical.Foundations.Prelude
import Cubical.Data.Nat as Nat
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.FinSet.Cardinality as NC
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size)
open import GroupoidCardinality using (hcard; sumFinite)
open import TwoFinite using (PiFinite2)
import FiniteHomSpaces as FH
import FiniteSetGroupoidFubini as FSF
import LoopLiftCounting as LL
import LoopCardinality as LC
import MonodromyAction as MA
import FiniteTransporters as FT
import RationalCounting as RC
open import SplitRationalPaths using (join-three)
open import SplitLoopFubiniPremise using (intrinsic-loop-fubini)
open import LoopUniformSummands6 using (fubini-to-uniform-loop-summands)
open import LoopStabilizerCount6 using
  (uniform-loop-summands-rationalize; loop-count-rationalize-to-stabilizer)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  abstract
    literal-loop-lift-mass :
      hcard (FSF.total-pi-finite (PiFinite2.finite-loop-groupoids base-fin b)
        (FH.LoopLift base-fin P fiber-fin b x))
      ≡ RC.r (Nat._·_
          (FT.stabilizer-count (MA.component-action P fiber-fin b)
            (MA.fundamental-group-finite P fiber-fin b base-fin)
            (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
          (loop-size (fiber-fin b) x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))
    literal-loop-lift-mass = join-three
      (hcard (FSF.total-pi-finite (PiFinite2.finite-loop-groupoids base-fin b)
        (FH.LoopLift base-fin P fiber-fin b x)))
      (sumFinite (MA.fundamental-group-finite P fiber-fin b base-fin)
        (λ c → RC.r (LL.loop-lift-count-class base-fin P fiber-fin b x c)
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))))
      (RC.r (NC.sum (ST.∥ b ≡ b ∥₂ , MA.fundamental-group-finite P fiber-fin b base-fin)
          (LL.loop-lift-count-class base-fin P fiber-fin b x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b)))
      (RC.r (Nat._·_
          (FT.stabilizer-count (MA.component-action P fiber-fin b)
            (MA.fundamental-group-finite P fiber-fin b base-fin)
            (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
          (loop-size (fiber-fin b) x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b)))
      (fubini-to-uniform-loop-summands base-fin P fiber-fin b x
        (intrinsic-loop-fubini base-fin P fiber-fin b x))
      (uniform-loop-summands-rationalize base-fin P fiber-fin b x)
      (loop-count-rationalize-to-stabilizer base-fin P fiber-fin b x)
