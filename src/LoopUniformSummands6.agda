{-# OPTIONS --cubical --safe #-}
module LoopUniformSummands6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import TwoFinite using (PiFinite2)
import FiniteHomSpaces as FH
import FiniteSetGroupoidFubini as FSF
import LoopLiftCounting as LL
import LoopCardinality as LC
import MonodromyAction as MA
import RationalCounting as RC
open import LoopCountArithmetic6 using (denominator-congruence)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  private
    lf = PiFinite2.finite-loop-groupoids base-fin b
    lifts = FH.LoopLift base-fin P fiber-fin b x
    gf = MA.fundamental-group-finite P fiber-fin b base-fin
    count = LL.loop-lift-count-class base-fin P fiber-fin b x
    Δ = LC.pi2-size b lf
    Δp = LC.pi2-positive b lf

  abstract
    compare-loop-summands : (c : ST.∥ b ≡ b ∥₂)
      → ST.rec isSetℚ
          (FSF.fubini-summand (PiFinite2.finite-loop-groupoids base-fin b)
            (FH.LoopLift base-fin P fiber-fin b x)) c
        ≡ RC.r (LL.loop-lift-count-class base-fin P fiber-fin b x c)
          (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
          (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b))
    compare-loop-summands = ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
      (λ p → denominator-congruence
        (LL.loop-lift-count base-fin P fiber-fin b x p)
        (loop-size lf p) Δ (loop-size-positive lf p) Δp
        (LC.double-loop-count-uniform b lf p))

  abstract
    fubini-to-uniform-loop-summands :
      FSF.FiniteSetFubiniStatement (PiFinite2.finite-loop-groupoids base-fin b)
        (FH.LoopLift base-fin P fiber-fin b x)
      → hcard (FSF.total-pi-finite (PiFinite2.finite-loop-groupoids base-fin b)
          (FH.LoopLift base-fin P fiber-fin b x))
        ≡ sumFinite (MA.fundamental-group-finite P fiber-fin b base-fin)
          (λ c → RC.r (LL.loop-lift-count-class base-fin P fiber-fin b x c)
            (LC.pi2-size b (PiFinite2.finite-loop-groupoids base-fin b))
            (LC.pi2-positive b (PiFinite2.finite-loop-groupoids base-fin b)))
    fubini-to-uniform-loop-summands fubini = fubini
      ∙ finiteSum-ext ℚAdd gf (ST.rec isSetℚ (FSF.fubini-summand lf lifts))
        (λ c → RC.r (count c) Δ Δp) compare-loop-summands
