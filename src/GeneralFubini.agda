{-# OPTIONS --cubical --safe #-}
module GeneralFubini where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import GenericFinite
open import GenericCardinality
open import GenericFubiniInterface
open import GenericFubiniSeed using (fubini-seed)
open import GenericConnectedStep using (fubini-to-connected-successor)
open import GenericDisconnected using (connected-to-general)

-- Stage k is the theorem for (k+1)-type bases and k-type fibers.
-- The recursive call is the full arbitrary-base theorem at the strictly
-- lower dimension, exactly matching the transport-lift loop family.
general-dependent-sum-theorem : {ℓ : Level} (k : ℕ)
  → FubiniStatement ℓ k
general-dependent-sum-theorem {ℓ = ℓ} zero = fubini-seed ℓ
general-dependent-sum-theorem (suc k) = connected-to-general (suc k)
  (fubini-to-connected-successor k (general-dependent-sum-theorem k))

-- Proof irrelevance extends the numerical formula to every supplied finite
-- structure on the total, not only the structure returned by the theorem.
general-dependent-sum-formula : {ℓ : Level} (k : ℕ) {B : Type ℓ}
  (β : PF (suc k) B) (P : B → Type ℓ) (φ : (b : B) → PF k (P b))
  (total-fin : PF (suc k) (Σ B P))
  → hcardN (suc k) total-fin ≡ fubiniRHS k β P φ
general-dependent-sum-formula k β P φ total-fin =
  hcardN-independent {n = suc k} total-fin
    (general-dependent-sum-theorem k β P φ .fst)
  ∙ general-dependent-sum-theorem k β P φ .snd
