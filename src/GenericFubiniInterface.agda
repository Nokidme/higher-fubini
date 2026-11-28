{-# OPTIONS --cubical --safe #-}
module GenericFubiniInterface where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import OpaqueRationalSums using (qsum)
open import GenericFinite
open import GenericCardinality

module _ {ℓ : Level} (n : ℕ) {B : Type ℓ}
  (β : PF (suc n) B) (P : B → Type ℓ)
  (φ : (b : B) → PF n (P b)) where

  fiberMass : ST.∥ B ∥₂ → ℚ
  fiberMass = ST.rec isSetℚ (λ b → hcardN n (φ b))

  fubiniRHS : ℚ
  fubiniRHS = qsum (_ , PF-components {n = suc n} β)
    (λ c → Rat._·_ (fiberMass c) (componentWeightN {n = n} β c))

  FubiniConclusion : Type ℓ
  FubiniConclusion = Σ[ tf ∈ PF (suc n) (Σ B P) ]
    (hcardN (suc n) tf ≡ fubiniRHS)

  fubiniConclusion-isProp : isProp FubiniConclusion
  fubiniConclusion-isProp = isPropΣ (PF-isProp (suc n)) (λ _ → isSetℚ _ _)

-- The natural-number argument is genuinely variable: stage n is T(n+1).
FubiniStatement : (ℓ : Level) → ℕ → Type (ℓ-suc ℓ)
FubiniStatement ℓ n = {B : Type ℓ} (β : PF (suc n) B)
  (P : B → Type ℓ) (φ : (b : B) → PF n (P b))
  → FubiniConclusion n β P φ

ConnectedStatement : (ℓ : Level) → ℕ → Type (ℓ-suc ℓ)
ConnectedStatement ℓ n = {B : Type ℓ} (β : PF (suc n) B)
  (b : B) (connected : isContr ST.∥ B ∥₂)
  (P : B → Type ℓ) (φ : (c : B) → PF n (P c))
  → Σ[ tf ∈ PF (suc n) (Σ B P) ]
    (hcardN (suc n) tf ≡ Rat._·_ (hcardN n (φ b)) (hcardN (suc n) β))
