{-# OPTIONS --cubical --safe #-}
module SplitRationalPaths where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_·_)

abstract
  weighted-congruence : (d o u v : ℚ) → u ≡ v
    → d · (o · u) ≡ d · (o · v)
  weighted-congruence d o u v p = cong (λ z → d · (o · z)) p

  join-three : (a b c d : ℚ) → a ≡ b → b ≡ c → c ≡ d → a ≡ d
  join-three a b c d p q r = p ∙ q ∙ r
