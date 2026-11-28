{-# OPTIONS --cubical --safe #-}
module K2ReflexivityProbeReview where

-- Diagnostic only: acceptance or rejection must be recorded from AgdaLab.
-- This file is not imported by the accepted theorem or its regressions.
open import Cubical.Foundations.Prelude
open import TwoCardinality using (hcard2)
open import HigherC2 using (K₂-finite)
open import HigherC2Checks using (two)

K₂-base-mass-by-refl : hcard2 K₂-finite ≡ two
K₂-base-mass-by-refl = refl
