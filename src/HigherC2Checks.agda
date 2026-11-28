{-# OPTIONS --cubical --safe #-}
module HigherC2Checks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤; suc-≤-suc; zero-≤)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
import RationalCounting as RC
open import TwoFinite
open import TwoCardinality
open import LoopCardinality using (loop-hcard-ratio; reciprocal-cong)
open import PathFibration using
  (path-total-finite; path-fibration-formula; hcard2-contractible)
open import RationalReciprocal using (one)
open import HigherC2

private
  pi1-count : loop-component-count K₂-finite base ≡ 1
  pi1-count = cong (λ f → fst (PiFiniteGroupoid.finite-components f))
      (piFiniteGroupoid-isProp (PiFinite2.finite-loop-groupoids K₂-finite base)
        base-loop-groupoid-finite)
    ∙ base-loop-component-count

  pi2-count : identity-2-loop-count K₂-finite base ≡ 2
  pi2-count = cong (λ f → fst (PiFiniteGroupoid.finite-loops f refl))
      (piFiniteGroupoid-isProp (PiFinite2.finite-loop-groupoids K₂-finite base)
        base-loop-groupoid-finite)
    ∙ base-doubleloop-count

  denominator-cong : (a : ℕ) {m n : ℕ} (mp : m > 0) (np : n > 0)
    → m ≡ n → RC.r a m mp ≡ RC.r a n np
  denominator-cong a mp np p = cong
    (λ (z : Σ[ k ∈ ℕ ] (k > 0)) → RC.r a (fst z) (snd z))
    (Σ≡Prop (λ _ → isProp≤) p)

half : ℚ
half = [ pos 1 / (1+ 1) ]
two : ℚ
two = [ pos 2 / (1+ 0) ]

-- All three are equalities about the intrinsic invariants of actual spaces.
K₂-base-mass : hcard2 K₂-finite ≡ two
K₂-base-mass = hcard2-connected K₂-finite base K₂-components-contractible
  ∙ cong (λ n → RC.r n (loop-component-count K₂-finite base)
      (loop-component-count-positive K₂-finite base)) pi2-count
  ∙ denominator-cong 2 (loop-component-count-positive K₂-finite base)
      (suc-≤-suc zero-≤) pi1-count

K₂-loop-mass : hcard (PiFinite2.finite-loop-groupoids K₂-finite base) ≡ half
K₂-loop-mass = loop-hcard-ratio base (PiFinite2.finite-loop-groupoids K₂-finite base)
  ∙ cong (λ n → RC.r n (identity-2-loop-count K₂-finite base)
      (identity-2-loop-count-positive K₂-finite base)) pi1-count
  ∙ denominator-cong 1 (identity-2-loop-count-positive K₂-finite base)
      (suc-≤-suc zero-≤) pi2-count

K₂-total-mass : hcard2 (path-total-finite base) ≡ one
K₂-total-mass = hcard2-contractible (path-total-finite base) (isContrSingl base)

K₂-path-fibration : hcard2 (path-total-finite base)
  ≡ Rat._·_ (hcard (PiFinite2.finite-loop-groupoids K₂-finite base))
      (hcard2 K₂-finite)
K₂-path-fibration = path-fibration-formula K₂-finite base K₂-components-contractible

K₂-numerical-product : one ≡ Rat._·_ half two
K₂-numerical-product = sym K₂-total-mass ∙ K₂-path-fibration
  ∙ cong₂ Rat._·_ K₂-loop-mass K₂-base-mass
