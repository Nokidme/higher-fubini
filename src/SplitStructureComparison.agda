{-# OPTIONS --cubical --safe #-}
module SplitStructureComparison where

open import Cubical.Foundations.Prelude
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard; hcard-structure-independent)
open import TwoFinite using (PiFinite2)
import TotalPiFinite2 as TF

abstract
  opaque-hcard-independence : {ℓ : Level} {X : Type ℓ}
    (f g : PiFiniteGroupoid X) → hcard f ≡ hcard g
  opaque-hcard-independence = hcard-structure-independent

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b)) where

  abstract
    actual-total-loop-witness-comparison : (tf : PiFinite2 (Σ B P))
      (b : B) (x : P b)
      → hcard (PiFinite2.finite-loop-groupoids tf (b , x))
        ≡ hcard (TF.total-loop-groupoid-finite base-fin P fiber-fin (b , x))
    actual-total-loop-witness-comparison tf b x =
      opaque-hcard-independence
        (PiFinite2.finite-loop-groupoids tf (b , x))
        (TF.total-loop-groupoid-finite base-fin P fiber-fin (b , x))
