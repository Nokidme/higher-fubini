{-# OPTIONS --cubical --safe #-}
module WeightedOrbitMass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Functions.Fibration using (totalEquiv)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber; isFinSetΣ)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Data.Rationals.Properties using (_·_)
import Cubical.HITs.SetQuotients as SQ
import Cubical.HITs.PropositionalTruncation as PT
open import ActionGroupoid using (Action; act)
open import ActionWeights using (orbit-weight)
import OrbitWeightRatio as AM
import FiniteOrbits as FO
import OrbitCounting as OS
import RationalCounting as RC
open import OpaqueRationalSums using (qsum; qsum-ext)
open import WeightedSumLaws using (qsum-scale; qsum-constant; ratio-scale)
open import WeightedFiniteFubini using (finite-fubini; qsum-equiv)

-- Same-universe finite actions suffice for the actual monodromy application.
-- Every displayed sum is the previously defined enumeration-independent sum.
module _ {ℓ : Level} {G : Group ℓ} {S : Type ℓ}
  (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where

  private
    O = FO.OrbitSet α gFin sFin
    of = FO.orbits-finite α gFin sFin
    π = OS.π α gFin sFin
    d = fst gFin
    dp = AM.group-positive α gFin sFin
    ff : (o : O) → isFinSet (fiber π o)
    ff o = isFinSetFiber (S , sFin) (O , of) π o
    fibers : O → FinSet ℓ
    fibers o = fiber π o , ff o
    totalFin = isFinSetΣ (O , of) fibers

  -- Finite-map partitioning, proved using actual fibers rather than sections.
  orbit-fiber-partition : (v : O → ℚ)
    → qsum (O , of) (λ o → qsum (fibers o) (λ _ → v o))
      ≡ qsum (S , sFin) (λ s → v (π s))
  orbit-fiber-partition v =
    sym (finite-fubini (O , of) fibers (λ z → v (fst z)))
    ∙ qsum-equiv (totalEquiv π) sFin totalFin (λ z → v (fst z))

  weighted-orbit-mass : (v : O → ℚ)
    → qsum (O , of) (λ o → orbit-weight α gFin sFin o · v o)
      ≡ RC.r 1 d dp · qsum (S , sFin) (λ s → v (π s))
  weighted-orbit-mass v =
    qsum-ext (O , of) (λ o → orbit-weight α gFin sFin o · v o)
      (λ o → RC.r 1 d dp · qsum (fibers o) (λ _ → v o))
      (λ o → cong (_· v o) (AM.orbit-weight-ratio α gFin sFin o)
        ∙ ratio-scale (fst (ff o)) d dp (v o)
        ∙ cong (RC.r 1 d dp ·_) (sym (qsum-constant (fibers o) (v o))))
    ∙ qsum-scale (O , of) (RC.r 1 d dp)
      (λ o → qsum (fibers o) (λ _ → v o))
    ∙ cong (RC.r 1 d dp ·_) (orbit-fiber-partition v)

  -- Arbitrary invariant rational functions descend to the quotient. Neither
  -- positivity of the weights nor orbit representatives are required.
  module _ (w : S → ℚ)
    (invariant : (g : ⟨ G ⟩) (s : S) → w (act α g s) ≡ w s) where

    descended-weight : O → ℚ
    descended-weight = SQ.rec isSetℚ w (λ x y → PT.rec (isSetℚ _ _)
      (λ { (g , p) → sym (invariant g x) ∙ cong w p }))

    invariant-weighted-orbit-mass :
      qsum (O , of) (λ o → orbit-weight α gFin sFin o · descended-weight o)
        ≡ RC.r 1 d dp · qsum (S , sFin) w
    invariant-weighted-orbit-mass = weighted-orbit-mass descended-weight
