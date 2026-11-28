{-# OPTIONS --cubical --safe #-}
module LoopCountArithmetic6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
import RationalCounting as RC

abstract
  denominator-congruence : (m d e : ℕ) (dp : d > 0) (ep : e > 0)
    → d ≡ e → RC.r m d dp ≡ RC.r m e ep
  denominator-congruence m d e dp ep q = cong (λ z → RC.r m (fst z) (snd z))
    (Σ≡Prop (λ _ → isProp≤) q)

  numerator-congruence : (m n d : ℕ) (dp : d > 0)
    → m ≡ n → RC.r m d dp ≡ RC.r n d dp
  numerator-congruence m n d dp p = cong (λ z → RC.r z d dp) p
