{-# OPTIONS --cubical --safe #-}
module BAutThree where

-- UNCHECKED until main accepts BAutMonodromy and this specialization.
-- This source tests the actual tautological n=3 cardinality only.
-- It does not formalize the full S3 action or any proper-stabilizer witness.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; suc-≤-suc; zero-≤)
open import Cubical.Data.Fin.LehmerCode using (factorial)
open import Cubical.Data.Rationals.Base using (ℚ; eq/)
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import RationalReciprocal using (one)
open import ActionWeights using (reciprocal-cong)
import RationalCounting as RC
open import BAutMonodromy public

three-positive : 3 > 0
three-positive = suc-≤-suc zero-≤

six-positive : 6 > 0
six-positive = suc-≤-suc zero-≤

three : ℚ
three = RC.r 3 1 one-positive

sixth : ℚ
sixth = RC.r 1 6 six-positive

half3 : ℚ
half3 = RC.r 1 2 two-positive

-- This is only the tiny numeral computation, not a transferred finite witness.
factorial-three : factorial 3 ≡ 6
factorial-three = refl

basepoint3 : BAut 3
basepoint3 = basepoint 3

abstract
  BAut3-cardinality-six : hcard2 (BAut-finite2 3) ≡ sixth
  BAut3-cardinality-six = BAut-base-cardinality basepoint3
    ∙ reciprocal-cong (factorial-positive 3) six-positive factorial-three

  tautological3-cardinality-three :
    hcard (tautological-finite basepoint3) ≡ three
  tautological3-cardinality-three = tautological-cardinality basepoint3

-- The actual dependent sum Σ (BAut 3) (tautological {n = 3}).
TautologicalTotal3 : Type₁
TautologicalTotal3 = TautologicalTotal 3

constructedfinite : PiFinite2 TautologicalTotal3
constructedfinite = tautological-total-finite 3 basepoint3

-- Tiny rational cross-product calculation: 3 · (1/6) = 1/2.
three-times-sixth : Rat._·_ three sixth ≡ half3
three-times-sixth = eq/ _ _ refl

abstract
  total3-symbolic-mass-for : (t : PiFinite2 TautologicalTotal3)
    → hcard2 t ≡ half3
  total3-symbolic-mass-for t =
    tautological-formula-for basepoint3 t
    ∙ cong₂ Rat._·_ tautological3-cardinality-three
        BAut3-cardinality-six
    ∙ three-times-sixth

  total3-mass : hcard2 constructedfinite ≡ half3
  total3-mass = total3-symbolic-mass-for constructedfinite

  -- Any independently supplied finite witness for the same actual total works.
  anytotalwitness : (t : PiFinite2 TautologicalTotal3)
    → hcard2 t ≡ half3
  anytotalwitness = total3-symbolic-mass-for
