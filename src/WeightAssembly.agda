{-# OPTIONS --cubical --safe #-}
module WeightAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Data.Rationals.Properties using (_·_; ·Assoc; ·Comm)
open import Cubical.Data.FinSet.Base
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import FiniteGroupoid using (PiFiniteGroupoid; component-weight)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2; component-weight2; point-weight2)
open import TotalPiFinite2 using (total-pi-finite2)
open import OpaqueRationalSums using (qsum; qsum-β; qsum-ext)
open import WeightedFiniteFubini using (qsum-equiv)
open import WeightedSumLaws using (qsum-scale)
open import MonodromyAction
import FiniteOrbits as FO
import ComponentOrbits as CO
import FiniteTotalComponents as FC
import ActionWeights as AW
import WeightedOrbitMass as WM
import OrbitWeightRatio as OR
import RationalCounting as RC
import FibrationProblem as Problem
open import GenericWeightAssembly using (generic-weight-assembly)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (b : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c)) where

  private
    tf = total-pi-finite2 base-fin P fiber-fin b connected
    α = component-action P fiber-fin b
    gf = fundamental-group-finite P fiber-fin b base-fin
    sf = PiFiniteGroupoid.finite-components (fiber-fin b)
    O = FO.OrbitSet α gf sf
    of = FO.orbits-finite α gf sf
    C = ST.∥ Σ B P ∥₂
    cf = PiFinite2.finite-components tf
    e : C ≃ O
    e = FC.total-components-equiv-monodromy-orbits base-fin b connected P fiber-fin
    w = component-weight (fiber-fin b)
    invariant = component-action-preserves-weight P fiber-fin b
    v = WM.descended-weight α gf sf w invariant
    ow = AW.orbit-weight α gf sf
    reciprocal = RC.r 1 (fst gf) (OR.group-positive α gf sf)

    -- The forward map has a propositional beta law at actual base-fiber
    -- points; no equality is assumed definitionally through connectedness.
    forward-base : (x : P b) → equivFun e ST.∣ b , x ∣₂ ≡ SQ.[ ST.∣ x ∣₂ ]
    forward-base x = cong
      (equivFun (FC.raw-equiv-finite-orbits base-fin b connected P fiber-fin))
      (CO.base-orbit-path b connected P x)

    inverse-base : (x : P b) → invEq e SQ.[ ST.∣ x ∣₂ ] ≡ ST.∣ b , x ∣₂
    inverse-base x = cong (invEq e) (sym (forward-base x))
      ∙ retEq e ST.∣ b , x ∣₂

  -- This premise concerns the existing intrinsic weight of the ACTUAL total
  -- space. It is an explicit remaining local input, never an axiom.
  LocalPointWeightLaw : ℚ → Type ℓ
  LocalPointWeightLaw d = (x : P b) → point-weight2 tf (b , x)
    ≡ d · (ow SQ.[ ST.∣ x ∣₂ ] · w ST.∣ x ∣₂)

  abstract
    -- The whole global descent/counting argument, conditional only on the
    -- displayed local weight law and an explicit scalar identification.
    assemble-from-point-weights : (d : ℚ)
      → d · reciprocal ≡ hcard2 base-fin
      → LocalPointWeightLaw d
      → hcard2 tf ≡ hcard (fiber-fin b) · hcard2 base-fin
    assemble-from-point-weights d scalar local =
      sym (qsum-β (C , cf) (component-weight2 tf))
      ∙ generic-weight-assembly α gf sf cf e w invariant
          (component-weight2 tf) d orbit-comparison
      ∙ ·Assoc d reciprocal (qsum (_ , sf) w)
      ∙ cong₂ _·_ scalar (qsum-β (_ , sf) w)
      ∙ ·Comm (hcard2 base-fin) (hcard (fiber-fin b))
      where
      orbit-comparison : (o : O)
        → component-weight2 tf (invEq e o) ≡ d · (ow o · v o)
      orbit-comparison = SQ.elimProp (λ _ → isSetℚ _ _)
        (ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
          (λ x → cong (component-weight2 tf) (inverse-base x) ∙ local x))

    finish-from-point-weights : (d : ℚ)
      → d · reciprocal ≡ hcard2 base-fin
      → LocalPointWeightLaw d
      → Problem.FibrationConclusion base-fin b connected P fiber-fin
    finish-from-point-weights d scalar local = tf ,
      assemble-from-point-weights d scalar local
