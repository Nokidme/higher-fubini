{-# OPTIONS --cubical --safe #-}
module OpaqueTotalFiniteness6 where

open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
import TotalPiFinite2 as TF

abstract
  total-space-finite : {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
    (b : B) (connected : isContr ST.∥ B ∥₂)
    (P : B → Type ℓ) (fiber-fin : (c : B) → PiFiniteGroupoid (P c))
    → PiFinite2 (Σ B P)
  total-space-finite base-fin b connected P fiber-fin =
    TF.total-pi-finite2 base-fin P fiber-fin b connected
