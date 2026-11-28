{-# OPTIONS --cubical --safe #-}
module GenericConnectedStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ
open import GenericFinite
open import GenericCardinality
open import GenericRational using (natℚ)
open import GenericFubiniInterface
open import GenericMonodromy
open import GenericLoopGeometry
open import GenericLoopWeights
import GenericLiftMass as LM
open import GenericUnitArithmetic
open import GenericWeightAssembly using (generic-weight-assembly)
open import OpaqueRationalSums using (qsum; qsum-ext)
open import WeightedSumLaws using (qsum-scale)
open import WeightedFiniteFubini using (qsum-equiv)
open import ActionGroupoid using (act)
import ActionWeights as AW
import FiniteTransporters as FT
import WeightedOrbitMass as WM
import OrbitWeightRatio as OR
import RationalCounting as RC

module _ {ℓ : Level} (n : ℕ) (ih : FubiniStatement ℓ n)
  {B : Type ℓ} (β : PF (suc (suc n)) B) (b : B)
  (connected : isContr ST.∥ B ∥₂) (P : B → Type ℓ)
  (φ : (c : B) → PF (suc n) (P c)) where
  private
    α = componentAction P b
    lf : PF (suc n) (b ≡ b)
    lf = PF-loop {n = suc n} β b
    gf = PF-components {n = suc n} lf
    sf = PF-components {n = suc n} (φ b)
    gp = OR.group-positive α gf sf
    e = total-orbit-equiv b connected P gf sf
    cf = total-components-finite b connected P gf sf
    D = doubleLoopMass {n = n} β b
    a = loopComponentWeight {n = n} β b

    liftFin : (c : B) (x : P c) (p : c ≡ c) → PF n (inverseLift P c x p)
    liftFin c x = inverseLift-finite P c x {n = n} (φ c)

    loop-result : (c : B) (x : P c)
      → FubiniConclusion n (PF-loop {n = suc n} β c)
          (inverseLift P c x) (liftFin c x)
    loop-result c x = ih (PF-loop {n = suc n} β c)
      (inverseLift P c x) (liftFin c x)

    total-loop-finite : (z : Σ B P) → PF (suc n) (z ≡ z)
    total-loop-finite (c , x) = PF-equiv {n = suc n}
      (inverseLiftTotal-equiv P c x) (loop-result c x .fst)

  abstract
    connected-total-finite : PF (suc (suc n)) (Σ B P)
    connected-total-finite =
      isOfHLevelΣ (suc (suc (suc (suc n)))) (PF-level {n = suc (suc n)} β)
        (λ c → isOfHLevelSuc (suc (suc (suc n))) (PF-level {n = suc n} (φ c))) ,
      (cf , total-loop-finite)

  private
    tf = connected-total-finite
    w = componentWeightN {n = n} (φ b)
    invariant = monodromy-preserves-recursive-weight {n = n} P φ b
    v = WM.descended-weight α gf sf w invariant
    ow = AW.orbit-weight α gf sf

    loop-mass : (x : P b)
      → hcardN (suc n) (PF-loop {n = suc n} tf (b , x))
        ≡ Rat._·_ (Rat._·_ (natℚ (FT.stabilizer-count α gf sf ST.∣ x ∣₂))
          (LM.fiberLoopMass {n = n} β P φ b x)) a
    loop-mass x =
      hcardN-equiv {n = suc n} (invEquiv (inverseLiftTotal-equiv P b x))
        (PF-loop {n = suc n} tf (b , x)) (loop-result b x .fst)
      ∙ loop-result b x .snd
      ∙ qsum-ext (_ , gf)
          (λ g → Rat._·_ (LM.liftMass {n = n} β P φ b x g) (componentWeightN lf g))
          (λ g → Rat._·_ a (LM.liftMass {n = n} β P φ b x g))
          (λ g → cong (Rat._·_ (LM.liftMass {n = n} β P φ b x g))
              (loop-component-weight-uniform {n = n} β b g)
            ∙ Rat.·Comm (LM.liftMass {n = n} β P φ b x g) a)
      ∙ qsum-scale (_ , gf) a (LM.liftMass {n = n} β P φ b x)
      ∙ cong (Rat._·_ a) (LM.stabilizer-mass-sum {n = n} β P φ b x)
      ∙ Rat.·Comm a _

    local-point-weight : (x : P b)
      → pointWeightN {n = suc n} tf (b , x)
        ≡ Rat._·_ D (Rat._·_
          (RC.r 1 (FT.stabilizer-count α gf sf ST.∣ x ∣₂)
            (FT.stabilizer-positive α gf sf ST.∣ x ∣₂))
          (pointWeightN {n = n} (φ b) x))
    local-point-weight x = loop-mass-inverse
      (hcardN (suc n) (PF-loop {n = suc n} tf (b , x)))
      (pointWeightN {n = suc n} tf (b , x))
      (natℚ (FT.stabilizer-count α gf sf ST.∣ x ∣₂))
      (LM.fiberLoopMass {n = n} β P φ b x) a D
      (RC.r 1 (FT.stabilizer-count α gf sf ST.∣ x ∣₂)
        (FT.stabilizer-positive α gf sf ST.∣ x ∣₂))
      (pointWeightN {n = n} (φ b) x)
      (loop-mass x) (pointWeightN-unit {n = suc n} tf (b , x))
      (nat-reciprocal-unit (FT.stabilizer-count α gf sf ST.∣ x ∣₂)
        (FT.stabilizer-positive α gf sf ST.∣ x ∣₂))
      (pointWeightN-unit {n = n} (φ b) x)
      (loop-double-unit {n = n} β b)

    orbit-comparison : (o : FiniteOrbit b connected P gf sf)
      → componentWeightN {n = suc n} tf (invEq e o)
        ≡ Rat._·_ D (Rat._·_ (ow o) (v o))
    orbit-comparison = SQ.elimProp (λ _ → isSetℚ _ _)
      (ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
        (λ x → cong (componentWeightN {n = suc n} tf)
            (cong (invEq e) (sym (total-orbit-base b connected P gf sf x))
              ∙ retEq e ST.∣ b , x ∣₂)
          ∙ local-point-weight x
          ∙ cong (λ r → Rat._·_ D (Rat._·_ r (pointWeightN {n = n} (φ b) x)))
              (sym (AW.orbit-weight-β α gf sf ST.∣ x ∣₂))))

    base-scalar : Rat._·_ D (RC.r 1 (fst gf) gp)
      ≡ pointWeightN {n = suc n} β b
    base-scalar = base-scalar-inverse (hcardN (suc n) lf)
      (pointWeightN {n = suc n} β b) (natℚ (fst gf)) a D (RC.r 1 (fst gf) gp)
      (loop-cardinality-uniform {n = n} β b)
      (pointWeightN-unit {n = suc n} β b)
      (nat-reciprocal-unit (fst gf) gp) (loop-double-unit {n = n} β b)

  connected-formula : hcardN (suc (suc n)) connected-total-finite
    ≡ Rat._·_ (hcardN (suc n) (φ b)) (hcardN (suc (suc n)) β)
  connected-formula = qsum-equiv (idEquiv ST.∥ Σ B P ∥₂)
      cf (PF-components {n = suc (suc n)} tf) (componentWeightN {n = suc n} tf)
    ∙ generic-weight-assembly α gf sf cf e w invariant
      (componentWeightN {n = suc n} tf) D orbit-comparison
    ∙ Rat.·Assoc D (RC.r 1 (fst gf) gp) (hcardN (suc n) (φ b))
    ∙ cong (λ r → Rat._·_ r (hcardN (suc n) (φ b))) base-scalar
    ∙ Rat.·Comm (pointWeightN {n = suc n} β b) (hcardN (suc n) (φ b))
    ∙ cong (Rat._·_ (hcardN (suc n) (φ b)))
        (sym (hcardN-connected {n = suc n} β b connected))

fubini-to-connected-successor : {ℓ : Level} (n : ℕ)
  → FubiniStatement ℓ n → ConnectedStatement ℓ (suc n)
fubini-to-connected-successor n ih β b connected P φ =
  connected-total-finite n ih β b connected P φ ,
  connected-formula n ih β b connected P φ
