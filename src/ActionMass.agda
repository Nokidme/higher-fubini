{-# OPTIONS --cubical --safe #-}
module ActionMass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0; sumCardFiber)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action)
open import ActionWeights using (orbit-weight; orbit-weight-β; hcard-as-orbit-sum)
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import PiFiniteAction using (action-pi-finite)
import FiniteOrbits as FO
import FiniteTransporters as FT
import OrbitStabilizer as OS
import RationalCounting as RC
open import RationalFiniteSum using (rationalize-finite-sum)

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    O = FO.OrbitSet α gFin sFin
    oFin = FO.orbits-finite α gFin sFin
    π = OS.π α gFin sFin
    module Gr = GroupStr (snd G)
  group-positive = isInhab→card>0 (⟨ G ⟩ , gFin) PT.∣ Gr.1g ∣₁
  orbit-fiber-size : O → ℕ
  orbit-fiber-size o = fst (isFinSetFiber (S , sFin) (O , oFin) π o)
  orbit-weight-ratio : (o : O)
    → orbit-weight α gFin sFin o ≡ RC.r (orbit-fiber-size o) (fst gFin) group-positive
  orbit-weight-ratio = SQ.elimProp (λ o → isSetℚ _ _)
    (λ x → orbit-weight-β α gFin sFin x
      ∙ sym (RC.orbit-stabilizer-ratio
        (OS.orbit-size α gFin sFin x) (FT.stabilizer-count α gFin sFin x)
        (fst gFin) (FT.stabilizer-positive α gFin sFin x) group-positive
        (OS.orbit-stabilizer-count α gFin sFin x)))

  -- Main finite action-groupoid mass formula for the PREVIOUSLY defined
  -- intrinsic hcard. No representative or transporter section is selected.
  action-mass : hcard (action-pi-finite α gFin sFin)
    ≡ RC.r (fst sFin) (fst gFin) group-positive
  action-mass = hcard-as-orbit-sum α gFin sFin
    ∙ finiteSum-ext ℚAdd oFin (orbit-weight α gFin sFin)
      (λ o → RC.r (orbit-fiber-size o) (fst gFin) group-positive) orbit-weight-ratio
    ∙ rationalize-finite-sum (fst gFin) group-positive (O , oFin) orbit-fiber-size
    ∙ cong (λ n → RC.r n (fst gFin) group-positive)
      (sym (sumCardFiber (S , sFin) (O , oFin) π))

-- The mass formula includes empty S. Group size is positive by its identity.
-- The higher-dimensional fibration theorem remains a separate proof goal.
