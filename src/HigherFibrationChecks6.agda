{-# OPTIONS --cubical --safe #-}
module HigherFibrationChecks6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight)
open import GroupoidCardinality using (hcard; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext; finiteSum-const)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import HigherC2
open import HigherC2Checks using (two; half; K₂-base-mass; K₂-loop-mass)
open import MonodromyChecks using (bool-groupoid)
open import PathFamily using (path-fiber-finite)
open import PathFibration using (path-total-finite)
open import RationalReciprocal using (one)
open import HigherFibration6 using (higher-fibration-theorem; higher-fibration-formula)
open import OpaqueTotalFiniteness6 using (total-space-finite)
import FiniteSums as FS

four : ℚ
four = [ pos 4 / (1+ 0) ]

abstract
  boolean-fiber-mass-two : hcard bool-groupoid ≡ two
  boolean-fiber-mass-two = finiteSum-ext ℚAdd
    (PiFiniteGroupoid.finite-components bool-groupoid)
    (component-weight bool-groupoid) (λ _ → one)
    (ST.elim (λ _ → isProp→isSet (isSetℚ _ _)) (λ _ → refl))
    ∙ finiteSum-const ℚAdd (PiFiniteGroupoid.finite-components bool-groupoid) one
    ∙ refl

  -- The total has two components.  This is not a connected-total special case.
  disconnected-higher-total-mass-four :
    hcard2 (total-space-finite K₂-finite base K₂-components-contractible
      (λ _ → Bool) (λ _ → bool-groupoid)) ≡ four
  disconnected-higher-total-mass-four =
    higher-fibration-formula K₂-finite base K₂-components-contractible
      (λ _ → Bool) (λ _ → bool-groupoid)
      (total-space-finite K₂-finite base K₂-components-contractible
        (λ _ → Bool) (λ _ → bool-groupoid))
    ∙ cong₂ Rat._·_ boolean-fiber-mass-two K₂-base-mass
    ∙ refl

  -- This time the fibers are non-set groupoids and the base has nonzero π₂.
  general-theorem-on-higher-path-family :
    hcard2 (path-total-finite base)
      ≡ Rat._·_ (hcard (path-fiber-finite K₂-finite K₂-components-contractible base base))
          (hcard2 K₂-finite)
  general-theorem-on-higher-path-family =
    higher-fibration-formula K₂-finite base K₂-components-contractible
      (λ c → base ≡ c)
      (path-fiber-finite K₂-finite K₂-components-contractible base)
      (path-total-finite base)
