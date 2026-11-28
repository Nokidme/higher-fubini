{-# OPTIONS --cubical --safe #-}
module DisconnectedFibrationInterface7 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-singleton)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2; component-weight2; hcard2-connected)
open import HigherFibration6 using (higher-fibration-theorem)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b)) where

  fiber-cardinality : ST.∥ B ∥₂ → ℚ
  fiber-cardinality = ST.rec isSetℚ (λ b → hcard (fiber-fin b))

  fiber-cardinality-β : (b : B)
    → fiber-cardinality ST.∣ b ∣₂ ≡ hcard (fiber-fin b)
  fiber-cardinality-β b = refl

  weighted-summand : ST.∥ B ∥₂ → ℚ
  weighted-summand c = Rat._·_ (fiber-cardinality c)
    (component-weight2 base-fin c)

  disconnected-rhs : ℚ
  disconnected-rhs = sumFinite (PiFinite2.finite-components base-fin)
    weighted-summand

  -- The target type constructs total finiteness and states the weighted
  -- formula. Its general inhabitant is the separate extension theorem.
  DisconnectedConclusion : Type ℓ
  DisconnectedConclusion = Σ[ total-fin ∈ PiFinite2 (Σ B P) ]
    (hcard2 total-fin ≡ disconnected-rhs)

  disconnected-rhs-connected : (b : B)
    → (connected : isContr ST.∥ B ∥₂)
    → disconnected-rhs
      ≡ Rat._·_ (hcard (fiber-fin b)) (hcard2 base-fin)
  disconnected-rhs-connected b connected =
    finiteSum-singleton ℚAdd (PiFinite2.finite-components base-fin)
      connected weighted-summand
    ∙ cong weighted-summand (connected .snd ST.∣ b ∣₂)
    ∙ cong (Rat._·_ (hcard (fiber-fin b)))
        (sym (hcard2-connected base-fin b connected))

  -- A compatibility instance, not the general disconnected-base proof.
  connected-instance : (b : B)
    → isContr ST.∥ B ∥₂ → DisconnectedConclusion
  connected-instance b connected =
    original .fst , original .snd
      ∙ sym (disconnected-rhs-connected b connected)
    where
    original = higher-fibration-theorem base-fin b connected P fiber-fin
