{-# OPTIONS --cubical --safe #-}
module OrbitWeightRatio where

-- Same intrinsic orbit-weight comparison as ActionMass, factored through
-- the proved opaque Sigma-cardinality law in OrbitCounting. The accepted
-- older source is unchanged; this is a performance boundary, not an axiom.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action)
open import ActionWeights using (orbit-weight; orbit-weight-β)
import FiniteOrbits as FO
import FiniteTransporters as FT
import OrbitCounting as OS
import RationalCounting as RC

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
  (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    O = FO.OrbitSet α gFin sFin
    of = FO.orbits-finite α gFin sFin
    π = OS.π α gFin sFin
    module Gr = GroupStr (snd G)

  group-positive = isInhab→card>0 (⟨ G ⟩ , gFin) PT.∣ Gr.1g ∣₁

  orbit-fiber-size : O → ℕ
  orbit-fiber-size o = fst (isFinSetFiber (S , sFin) (O , of) π o)

  orbit-weight-ratio : (o : O)
    → orbit-weight α gFin sFin o ≡ RC.r (orbit-fiber-size o) (fst gFin) group-positive
  orbit-weight-ratio = SQ.elimProp (λ _ → isSetℚ _ _)
    (λ x → orbit-weight-β α gFin sFin x
      ∙ sym (RC.orbit-stabilizer-ratio
        (OS.orbit-size α gFin sFin x) (FT.stabilizer-count α gFin sFin x)
        (fst gFin) (FT.stabilizer-positive α gFin sFin x) group-positive
        (OS.orbit-stabilizer-count α gFin sFin x)))
