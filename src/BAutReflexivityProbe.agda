{-# OPTIONS --cubical --safe #-}
module BAutReflexivityProbe where

-- Isolated diagnostic; its actual terminal outcome is recorded separately.
-- No claim is made that the abstract constructed total witness unfolds.
open import Cubical.Foundations.Prelude
open import TwoCardinality using (hcard2)
open import GroupoidCardinality using (hcard)
open import BAutMonodromy

BAut2-base-by-refl : hcard2 (BAut-finite2 2) ≡ half
BAut2-base-by-refl = refl

tautological2-fiber-by-refl : hcard (tautological-finite basepointBool) ≡ two
tautological2-fiber-by-refl = refl
