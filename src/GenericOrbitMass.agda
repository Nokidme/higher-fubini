{-# OPTIONS --cubical --safe #-}
module GenericOrbitMass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.Rationals.Properties using (_·_; ·IdR)
open import ActionGroupoid using (Action)
open import OpaqueRationalSums using (qsum; qsum-ext)
open import WeightedSumLaws using (qsum-constant; ratio-scale)
open import ActionWeights using (orbit-weight)
import WeightedOrbitMass as WM
import FiniteOrbits as FO
import OrbitWeightRatio as OR
import RationalCounting as RC

module _ {ℓ : Level} {G : Group ℓ} {S : Type ℓ}
  (α : Action G S) (gf : isFinSet ⟨ G ⟩) (sf : isFinSet S) where
  private
    O = FO.OrbitSet α gf sf
    of = FO.orbits-finite α gf sf
    gp = OR.group-positive α gf sf
    one : ℚ
    one = [ pos 1 / (1+ 0) ]

  abstract
    generic-orbit-mass : qsum (O , of) (orbit-weight α gf sf)
      ≡ RC.r (fst sf) (fst gf) gp
    generic-orbit-mass =
      qsum-ext (O , of) (orbit-weight α gf sf)
        (λ o → orbit-weight α gf sf o · one)
        (λ o → sym (·IdR (orbit-weight α gf sf o)))
      ∙ WM.weighted-orbit-mass α gf sf (λ _ → one)
      ∙ cong (RC.r 1 (fst gf) gp ·_) (qsum-constant (S , sf) one)
      ∙ sym (ratio-scale (fst sf) (fst gf) gp one)
      ∙ ·IdR (RC.r (fst sf) (fst gf) gp)
