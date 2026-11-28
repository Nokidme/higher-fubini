{-# OPTIONS --cubical --safe #-}
module GenericFubiniSeed where

-- T1 is supplied by the actual finite-set/groupoid theorem.  The recursive
-- cardinality is compared with the accepted intrinsic cardinality; neither
-- finiteness nor its scalar formula is assumed for a new total space.
open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base using (FinSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericGeometryBridges
open import GenericCardinality
open import GenericFubiniInterface
open import GenericLowDimensional
open import FiniteGroupoid using (PiFiniteGroupoid)
open import OpaqueRationalSums using (qsum; qsum-β; qsum-ext)
import FiniteSetGroupoidFubini as GF
import FiniteSetFubiniMass as FM

module _ {ℓ : Level} {B : Type ℓ} (β : PF 1 B)
  (P : B → Type ℓ) (φ : (b : B) → PF 0 (P b)) where

  private
    old-base : PiFiniteGroupoid B
    old-base = PF1→PiFiniteGroupoid β

    finite-fibers : B → FinSet ℓ
    finite-fibers b = P b , φ b

  seed-total-finite : PF 1 (Σ B P)
  seed-total-finite = PiFiniteGroupoid→PF1
    (GF.total-pi-finite old-base finite-fibers)

  seed-summand-comparison : (c : ST.∥ B ∥₂)
    → ST.rec isSetℚ (GF.fubini-summand old-base finite-fibers) c
      ≡ Rat._·_ (fiberMass 0 β P φ c) (componentWeightN {n = 0} β c)
  seed-summand-comparison =
    ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
      (λ b → sym (natural-times-pointWeightN1 β b (fst (φ b))))

  seed-rhs-comparison : GF.fubini-rhs old-base finite-fibers
    ≡ fubiniRHS 0 β P φ
  seed-rhs-comparison =
    sym (qsum-β (_ , PF-components {n = 1} β)
      (ST.rec isSetℚ (GF.fubini-summand old-base finite-fibers)))
    ∙ qsum-ext (_ , PF-components {n = 1} β)
        (ST.rec isSetℚ (GF.fubini-summand old-base finite-fibers))
        (λ c → Rat._·_ (fiberMass 0 β P φ c) (componentWeightN {n = 0} β c))
        seed-summand-comparison

  seed-mass : hcardN 1 seed-total-finite ≡ fubiniRHS 0 β P φ
  seed-mass = hcardN1-hcard-any seed-total-finite
    (GF.total-pi-finite old-base finite-fibers)
    ∙ FM.finite-set-fubini-mass old-base finite-fibers
    ∙ seed-rhs-comparison

fubini-seed : (ℓ : Level) → FubiniStatement ℓ 0
fubini-seed ℓ β P φ = seed-total-finite β P φ , seed-mass β P φ
