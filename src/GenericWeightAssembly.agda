{-# OPTIONS --cubical --safe #-}
module GenericWeightAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Rationals.Base using (ℚ)
open import Cubical.Data.Rationals.Properties using (_·_)
open import ActionGroupoid using (Action; act)
import FiniteOrbits as FO
import ActionWeights as AW
import WeightedOrbitMass as WM
import OrbitWeightRatio as OR
import RationalCounting as RC
import FiniteTransporters as FT
import Cubical.HITs.SetQuotients as SQ
open import OpaqueRationalSums using (qsum; qsum-ext)
open import WeightedFiniteFubini using (qsum-equiv)
open import WeightedSumLaws using (qsum-scale)

module _ {ℓ : Level} {G : Group ℓ} {S : Type ℓ}
  (α : Action G S) (gf : isFinSet ⟨ G ⟩) (sf : isFinSet S) where
  abstract
    replace-stabilizer-weight : (s : S) (d h : ℚ)
      → d · (RC.r 1 (FT.stabilizer-count α gf sf s)
          (FT.stabilizer-positive α gf sf s) · h)
        ≡ d · (AW.orbit-weight α gf sf SQ.[ s ] · h)
    replace-stabilizer-weight s d h = cong (λ q → d · (q · h))
      (sym (AW.orbit-weight-β α gf sf s))

module _ {ℓ : Level} {G : Group ℓ} {S C : Type ℓ}
  (α : Action G S) (gf : isFinSet ⟨ G ⟩) (sf : isFinSet S)
  (cf : isFinSet C) (e : C ≃ FO.OrbitSet α gf sf)
  (w : S → ℚ) (invariant : (g : ⟨ G ⟩) (s : S) → w (act α g s) ≡ w s)
  (φ : C → ℚ) (d : ℚ) where

  private
    O = FO.OrbitSet α gf sf
    of = FO.orbits-finite α gf sf
    ow = AW.orbit-weight α gf sf
    v = WM.descended-weight α gf sf w invariant
    reciprocal = RC.r 1 (fst gf) (OR.group-positive α gf sf)

  abstract
    generic-weight-assembly : ((o : O)
      → φ (invEq e o) ≡ d · (ow o · v o))
      → qsum (_ , cf) φ ≡ d · (reciprocal · qsum (_ , sf) w)
    generic-weight-assembly compare =
      qsum-equiv (invEquiv e) of cf φ
      ∙ qsum-ext (O , of) (λ o → φ (invEq e o))
          (λ o → d · (ow o · v o)) compare
      ∙ qsum-scale (O , of) d (λ o → ow o · v o)
      ∙ cong (d ·_) (WM.invariant-weighted-orbit-mass α gf sf w invariant)
