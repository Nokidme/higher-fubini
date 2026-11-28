{-# OPTIONS --cubical --safe #-}
module RationalReciprocal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.Int as Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_]; eq/; ℕ₊₁→ℤ)
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (positive-denominator)
import RationalCounting as RC

one : ℚ
one = [ pos 1 / (1+ 0) ]

-- Both positive cardinalities are used as denominators. No inverse of zero.
reciprocal-ratios : (m n : ℕ) (mp : m > 0) (np : n > 0)
  → Rat._·_ (RC.r m n np) (RC.r n m mp) ≡ one
reciprocal-ratios m n mp np = eq/ _ _
  (Int.·IdR (pos m Int.· pos n)
    ∙ Int.·Comm (pos m) (pos n)
    ∙ cong₂ Int._·_
        (sym (cong pos (RC.positive-denominator-value n np)))
        (sym (cong pos (RC.positive-denominator-value m mp)))
    ∙ sym (RC.positive-denominator-product
        (positive-denominator n np) (positive-denominator m mp)))
