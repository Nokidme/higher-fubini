{-# OPTIONS --cubical --safe #-}
module LoopLiftMassChecks6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2; piFiniteGroupoid-isProp)
open import HigherC2
open import HigherC2Checks using (half)
open import MonodromyChecks using (bool-groupoid)
import MonodromyAction as MA
import FiniteHomSpaces as FH
import FiniteSetGroupoidFubini as FSF
import FiniteTransporters as FT
import LoopCardinality as LC
import RationalCounting as RC
open import LoopCountArithmetic6 using (denominator-congruence; numerator-congruence)
open import ContractibleStabilizer6 using (stabilizer-count-one)
open import LoopLiftMass6 using (literal-loop-lift-mass)
open import SplitRationalPaths using (join-three)

abstract
  boolean-loop-count-one : (x : Bool) → loop-size bool-groupoid x ≡ 1
  boolean-loop-count-one x = refl

  higher-double-loop-count-two :
    LC.pi2-size base (PiFinite2.finite-loop-groupoids K₂-finite base) ≡ 2
  higher-double-loop-count-two =
    cong (λ f → fst (PiFiniteGroupoid.finite-loops f refl))
      (piFiniteGroupoid-isProp (PiFinite2.finite-loop-groupoids K₂-finite base)
        base-loop-groupoid-finite)
    ∙ base-doubleloop-count

  higher-boolean-stabilizer-one : (x : Bool)
    → FT.stabilizer-count
        (MA.component-action (λ _ → Bool) (λ _ → bool-groupoid) base)
        (MA.fundamental-group-finite (λ _ → Bool) (λ _ → bool-groupoid) base K₂-finite)
        (PiFiniteGroupoid.finite-components bool-groupoid) ST.∣ x ∣₂ ≡ 1
  higher-boolean-stabilizer-one x = stabilizer-count-one
    (MA.component-action (λ _ → Bool) (λ _ → bool-groupoid) base)
    (MA.fundamental-group-finite (λ _ → Bool) (λ _ → bool-groupoid) base K₂-finite)
    (PiFiniteGroupoid.finite-components bool-groupoid)
    base-loop-components-contractible ST.∣ x ∣₂

abstract
  higher-boolean-loop-lift-mass : (x : Bool)
    → hcard (FSF.total-pi-finite (PiFinite2.finite-loop-groupoids K₂-finite base)
        (FH.LoopLift K₂-finite (λ _ → Bool) (λ _ → bool-groupoid) base x)) ≡ half
  higher-boolean-loop-lift-mass x = join-three
    (hcard (FSF.total-pi-finite (PiFinite2.finite-loop-groupoids K₂-finite base)
      (FH.LoopLift K₂-finite (λ _ → Bool) (λ _ → bool-groupoid) base x)))
    (RC.r (Nat._·_
      (FT.stabilizer-count
        (MA.component-action (λ _ → Bool) (λ _ → bool-groupoid) base)
        (MA.fundamental-group-finite (λ _ → Bool) (λ _ → bool-groupoid) base K₂-finite)
        (PiFiniteGroupoid.finite-components bool-groupoid) ST.∣ x ∣₂)
      (loop-size bool-groupoid x))
      (LC.pi2-size base (PiFinite2.finite-loop-groupoids K₂-finite base))
      (LC.pi2-positive base (PiFinite2.finite-loop-groupoids K₂-finite base)))
    (RC.r 1 (LC.pi2-size base (PiFinite2.finite-loop-groupoids K₂-finite base))
      (LC.pi2-positive base (PiFinite2.finite-loop-groupoids K₂-finite base))) half
    (literal-loop-lift-mass K₂-finite (λ _ → Bool) (λ _ → bool-groupoid) base x)
    (numerator-congruence
      (Nat._·_ (FT.stabilizer-count
        (MA.component-action (λ _ → Bool) (λ _ → bool-groupoid) base)
        (MA.fundamental-group-finite (λ _ → Bool) (λ _ → bool-groupoid) base K₂-finite)
        (PiFiniteGroupoid.finite-components bool-groupoid) ST.∣ x ∣₂)
        (loop-size bool-groupoid x)) 1
      (LC.pi2-size base (PiFinite2.finite-loop-groupoids K₂-finite base))
      (LC.pi2-positive base (PiFinite2.finite-loop-groupoids K₂-finite base))
      (cong₂ Nat._·_ (higher-boolean-stabilizer-one x) (boolean-loop-count-one x)))
    (denominator-congruence 1
      (LC.pi2-size base (PiFinite2.finite-loop-groupoids K₂-finite base)) 2
      (LC.pi2-positive base (PiFinite2.finite-loop-groupoids K₂-finite base))
      (suc-≤-suc zero-≤) higher-double-loop-count-two)
