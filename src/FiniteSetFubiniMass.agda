{-# OPTIONS --cubical --safe #-}
module FiniteSetFubiniMass where

-- Quantitative finite-set Fubini for the intrinsic finite-groupoid
-- cardinality.  The only reindexing is along the actual finite map on
-- set-truncated components.  Its fibers are identified locally with the
-- inverse-loop orbit sets from FiniteSetComponentOrbits.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using
  (_≃_; fiber; compEquiv; equivFun; retEq)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (_·_)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.FinSet.Cardinality using (sumCardFiber)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Functions.Fibration using (totalEquiv)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ

open import FiniteGroupoid using
  (PiFiniteGroupoid; component-weight; component-weight-β;
   loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard)
open import OpaqueRationalSums using (qsum; qsum-β; qsum-ext)
open import WeightedFiniteFubini using (finite-fubini; qsum-equiv)
open import RationalFiniteSum using (rationalize-finite-sum)
open import ActionWeights using (orbit-weight; orbit-weight-β; reciprocal-cong)
open import FiniteDescent using (cardOf; cardOf-equiv)

import RationalCounting as RC
import FiniteTruncatedFibers as TF
import FiniteOrbits as FO
import FiniteTransporters as FT
import OrbitCounting as OS
import OrbitWeightRatio as OR
import FiniteSetGroupoidFubini as GF
import FiniteSetComponentOrbits as CO
import FiberStabilizerLoops as FSL
open import GenericOrbitMass using (generic-orbit-mass)

module _ {ℓ : Level} {X : Type ℓ}
  (Xfin : PiFiniteGroupoid X) (F : X → FinSet ℓ) where

  private
    E : Type ℓ
    E = GF.Total Xfin F

    p : E → X
    p = GF.projection Xfin F

    B : Type ℓ
    B = ST.∥ X ∥₂

    C : Type ℓ
    C = ST.∥ E ∥₂

    k : C → B
    k = ST.map p

    bFin : isFinSet B
    bFin = PiFiniteGroupoid.finite-components Xfin

    cFin : isFinSet C
    cFin = GF.finite-total-components Xfin F

    fiber-fin : (b : B) → isFinSet (fiber k b)
    fiber-fin = TF.FiniteTruncatedFiberOverComponent p bFin
      (GF.finite-truncated-projection-fiber Xfin F)
      (GF.finite-truncated-base-loop Xfin F)

    fibers : B → FinSet ℓ
    fibers b = fiber k b , fiber-fin b

    total-fibers-fin : isFinSet (Σ[ b ∈ B ] fst (fibers b))
    total-fibers-fin = isFinSetΣ (B , bFin) fibers

    total-weight : C → ℚ
    total-weight = component-weight (GF.total-pi-finite Xfin F)

  ------------------------------------------------------------------------
  -- The local orbit comparison over an actual base point.

  module Local (x : X) where

    private
      α = CO.fiber-loop-action Xfin F x
      gf = CO.gf Xfin F x
      sf = CO.sf Xfin F x
      O = FO.OrbitSet α gf sf
      of = FO.orbits-finite α gf sf
      e = CO.orbit-set≃truncated-projection-fiber Xfin F x
      eFiber = CO.projection-fiber≃finite-fiber Xfin F x

    -- Every ordinary projection-fiber point is propositionally canonicalized
    -- to the actual finite-fiber point supplied by fiberEquiv.  This lets the
    -- pinned beta rule for e apply without choosing any representative.
    canonical-fiber-point : (a : fiber p x)
      → a ≡ CO.fiber-point Xfin F x (equivFun eFiber a)
    canonical-fiber-point a = sym (retEq eFiber a)

    truncated-fiber-point : (a : fiber p x) → fiber k ST.∣ x ∣₂
    truncated-fiber-point a = ST.∣ fst a ∣₂ , cong ST.∣_∣₂ (snd a)

    orbit-image : (a : fiber p x)
      → equivFun e (SQ.[ ST.∣ a ∣₂ ]) ≡ truncated-fiber-point a
    orbit-image a =
      cong (equivFun e)
        (cong (SQ.[_]) (cong ST.∣_∣₂ (canonical-fiber-point a)))
      ∙ CO.orbit-set≃truncated-projection-fiber-β Xfin F x
          (equivFun eFiber a)
      ∙ sym (cong truncated-fiber-point (canonical-fiber-point a))

    -- RawStabilizer is definitionally the stabilizer of α at the displayed
    -- component.  The new geometric equivalence therefore compares its
    -- finite cardinality with the actual loop space of the total point.
    stabilizer-card : (a : fiber p x)
      → cardOf (FT.stabilizer-finite α gf sf ST.∣ a ∣₂)
        ≡ cardOf (GF.finite-total-loops Xfin F (fst a))
    stabilizer-card a = cardOf-equiv
      (FSL.fiber-stabilizer≃loops p (PiFiniteGroupoid.groupoid Xfin) x
        (isFinSet→isSet (CO.projection-fiber-finite Xfin F x)) a)
      (FT.stabilizer-finite α gf sf ST.∣ a ∣₂)
      (GF.finite-total-loops Xfin F (fst a))

    weight-at-fiber-point : (a : fiber p x)
      → total-weight ST.∣ fst a ∣₂
        ≡ orbit-weight α gf sf (SQ.[ ST.∣ a ∣₂ ])
    weight-at-fiber-point a =
      component-weight-β (GF.total-pi-finite Xfin F) (fst a)
      ∙ reciprocal-cong
          (loop-size-positive (GF.total-pi-finite Xfin F) (fst a))
          (FT.stabilizer-positive α gf sf ST.∣ a ∣₂)
          (sym (stabilizer-card a))
      ∙ sym (orbit-weight-β α gf sf ST.∣ a ∣₂)

    orbit-weight-comparison : (o : O)
      → total-weight (fst (equivFun e o)) ≡ orbit-weight α gf sf o
    orbit-weight-comparison = SQ.elimProp (λ _ → isSetℚ _ _)
      (ST.elim
        (λ _ → isProp→isSet (isSetℚ _ _))
        (λ a →
          cong total-weight (cong fst (orbit-image a))
          ∙ weight-at-fiber-point a))

    -- The optimized action-mass calculation is reproduced here directly,
    -- using only OrbitWeightRatio plus rationalized finite sums.  In
    -- particular this does not import the older ActionMass dependency.
    orbit-mass : qsum (O , of) (orbit-weight α gf sf)
      ≡ RC.r (fst sf) (fst gf) (OR.group-positive α gf sf)
    orbit-mass = generic-orbit-mass α gf sf

    fiber-card : fst sf ≡ fst (F x .snd)
    fiber-card =
      cardOf-equiv
        (ST.setTruncIdempotent≃
          (isFinSet→isSet (CO.projection-fiber-finite Xfin F x)))
        sf (CO.projection-fiber-finite Xfin F x)
      ∙ cardOf-equiv eFiber (CO.projection-fiber-finite Xfin F x) (F x .snd)

    loop-card : fst gf ≡ loop-size Xfin x
    loop-card = cardOf-equiv
      (ST.setTruncIdempotent≃
        (isFinSet→isSet (PiFiniteGroupoid.finite-loops Xfin x)))
      gf (PiFiniteGroupoid.finite-loops Xfin x)

    native-ratio : RC.r (fst sf) (fst gf) (OR.group-positive α gf sf)
      ≡ GF.fubini-summand Xfin F x
    native-ratio = RC.r-cross-multiply
      (fst sf) (fst (F x .snd)) (fst gf) (loop-size Xfin x)
      (OR.group-positive α gf sf) (loop-size-positive Xfin x)
      (cong (λ n → n · loop-size Xfin x) fiber-card
       ∙ cong (fst (F x .snd) ·_) (sym loop-card))

    local-sum : qsum (fibers ST.∣ x ∣₂)
        (λ z → total-weight (fst z))
      ≡ GF.fubini-summand Xfin F x
    local-sum =
      qsum-equiv e of (fiber-fin ST.∣ x ∣₂)
        (λ z → total-weight (fst z))
      ∙ qsum-ext (O , of)
          (λ o → total-weight (fst (equivFun e o)))
          (orbit-weight α gf sf) orbit-weight-comparison
      ∙ orbit-mass
      ∙ native-ratio

  ------------------------------------------------------------------------
  -- Actual finite-map partition, followed by its pointwise local orbit mass.

  component-partition : hcard (GF.total-pi-finite Xfin F)
    ≡ qsum (B , bFin)
        (λ b → qsum (fibers b) (λ z → total-weight (fst z)))
  component-partition =
    sym (qsum-β (C , cFin) total-weight)
    ∙ qsum-ext (C , cFin) total-weight
        (λ c → total-weight (fst (snd (equivFun (totalEquiv k) c))))
        (λ c → refl)
    ∙ sym (qsum-equiv (totalEquiv k) cFin total-fibers-fin
        (λ z → total-weight (fst (snd z))))
    ∙ finite-fubini (B , bFin) fibers
        (λ z → total-weight (fst (snd z)))

  -- This is the requested equality of the *already defined* hcard of the
  -- actual dependent total space with the finite-set Fubini right-hand side.
  finite-set-fubini-mass : GF.FiniteSetFubiniStatement Xfin F
  finite-set-fubini-mass =
    component-partition
    ∙ qsum-ext (B , bFin)
        (λ b → qsum (fibers b) (λ z → total-weight (fst z)))
        (ST.rec isSetℚ (GF.fubini-summand Xfin F))
        (ST.elim
          (λ _ → isProp→isSet (isSetℚ _ _))
          (Local.local-sum))
    ∙ qsum-β (B , bFin) (ST.rec isSetℚ (GF.fubini-summand Xfin F))

  -- A short public spelling for downstream imports.
  finite-set-fubini = finite-set-fubini-mass

  -- Stable spelling for the concrete higher-fibration integration.
  finite-set-groupoid-fubini : GF.FiniteSetFubiniStatement Xfin F
  finite-set-groupoid-fubini = finite-set-fubini-mass
