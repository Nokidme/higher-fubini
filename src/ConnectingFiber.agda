{-# OPTIONS --cubical --safe #-}
module ConnectingFiber where

-- A small generic fibration calculation used by ConnectingMap.  It is not
-- the sibling-owned computation of `fiber (cong fst) refl`; rather it is the
-- ordinary fiber of the first projection of an arbitrary homotopy fiber.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Fibration using (fiberEquiv)

module _ {ℓ ℓ' : Level} {A : Type ℓ} {C : Type ℓ'}
  (f : A → C) (c₀ : C) (a₀ : A) where

  HomotopyFiber : Type (ℓ-max ℓ ℓ')
  HomotopyFiber = fiber f c₀

  homotopy-fiber-inclusion : HomotopyFiber → A
  homotopy-fiber-inclusion = fst

  -- Cubical's `fiberEquiv` specializes to this canonical untruncated
  -- equivalence; no choice of a path in a fiber is made.
  fiber-homotopy-fiber-inclusion≃ :
    fiber homotopy-fiber-inclusion a₀ ≃ (f a₀ ≡ c₀)
  fiber-homotopy-fiber-inclusion≃ =
    fiberEquiv (λ a → f a ≡ c₀) a₀
