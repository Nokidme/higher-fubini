{-# OPTIONS --cubical --safe #-}
module LoopStabilizerCount6 where

open import Cubical.Foundations.Prelude
import Cubical.Data.Nat as Nat
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.FinSet.Cardinality as NC
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size)
open import GroupoidCardinality using (sumFinite)
open import TwoFinite using (PiFinite2)
import LoopLiftCounting as LL
import LoopCardinality as LC
import MonodromyAction as MA
import FiniteTransporters as FT
import RationalCounting as RC
open import RationalFiniteSum using (rationalize-finite-sum)
open import LoopCountArithmetic6 using (numerator-congruence)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  private
    lf = PiFinite2.finite-loop-groupoids base-fin b
    gf = MA.fundamental-group-finite P fiber-fin b base-fin
    count = LL.loop-lift-count-class base-fin P fiber-fin b x
    Δ = LC.pi2-size b lf
    Δp = LC.pi2-positive b lf
    support-size = FT.stabilizer-count (MA.component-action P fiber-fin b)
      gf (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂

  abstract
    uniform-loop-summands-rationalize :
      sumFinite (MA.fundamental-group-finite P fiber-fin b base-fin)
        (λ c → RC.r (LL.loop-lift-count-class base-fin P fiber-fin b x c)
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b)))
      ≡ RC.r (NC.sum (ST.∥ b ≡ b ∥₂ , MA.fundamental-group-finite P fiber-fin b base-fin)
          (LL.loop-lift-count-class base-fin P fiber-fin b x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))
    uniform-loop-summands-rationalize = rationalize-finite-sum Δ Δp (_ , gf) count

  abstract
    loop-count-rationalize-to-stabilizer :
      RC.r (NC.sum (ST.∥ b ≡ b ∥₂ , MA.fundamental-group-finite P fiber-fin b base-fin)
          (LL.loop-lift-count-class base-fin P fiber-fin b x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))
      ≡ RC.r (Nat._·_
          (FT.stabilizer-count (MA.component-action P fiber-fin b)
            (MA.fundamental-group-finite P fiber-fin b base-fin)
            (PiFiniteGroupoid.finite-components (fiber-fin b)) ST.∣ x ∣₂)
          (loop-size (fiber-fin b) x))
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))
    loop-count-rationalize-to-stabilizer = numerator-congruence
      (NC.sum (ST.∥ b ≡ b ∥₂ , gf) count)
      (Nat._·_ support-size (loop-size (fiber-fin b) x)) Δ Δp
      (LL.loop-lift-cardinal-sum base-fin P fiber-fin b x)
