{-# OPTIONS --cubical --safe #-}
module PathFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard; hcard-structure-independent)
open import TwoFinite
open import TwoCardinality using (hcard2)
open import PathFibration using (path-total-finite; path-fibration-formula)
import FibrationProblem as Problem

module _ {ℓ : Level} {B : Type ℓ} (fin : PiFinite2 B)
  (connected : isContr ST.∥ B ∥₂) where

  merely-path : (x y : B) → ∥ x ≡ y ∥₁
  merely-path x y = Iso.fun ST.PathIdTrunc₀Iso
    (sym (snd connected ST.∣ x ∣₂) ∙ snd connected ST.∣ y ∣₂)

  -- Only a proposition (the finiteness structure), never a selected path,
  -- is extracted from mere connectedness.
  path-fiber-finite : (x y : B) → PiFiniteGroupoid (x ≡ y)
  path-fiber-finite x y = PT.rec piFiniteGroupoid-isProp
    (λ p → subst (λ z → PiFiniteGroupoid (x ≡ z)) p
      (PiFinite2.finite-loop-groupoids fin x))
    (merely-path x y)

  path-family-conclusion : (b : B)
    → Problem.FibrationConclusion fin b connected (λ y → b ≡ y)
        (path-fiber-finite b)
  path-family-conclusion b = path-total-finite b ,
    (path-fibration-formula fin b connected
      ∙ cong (λ q → Rat._·_ q (hcard2 fin))
        (hcard-structure-independent (PiFinite2.finite-loop-groupoids fin b)
          (path-fiber-finite b b)))
