{-# OPTIONS --cubical --safe #-}
module FiniteIndexedGeometry7 where

-- UNCHECKED DRAFT.  Source names/argument order inspected against Cubical
-- d69d74c8da03c70325718f96d578d51b622e1dbf; no compiler has been run.
-- Only finite-indexed geometry is used here, not connected-base Fubini.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using
  (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Sigma using (Σ-contractFstIso; ΣPathIsoPathΣ)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinSet→isSet)
import Cubical.HITs.SetTruncation as ST

module _ {ℓ : Level} {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ) where

  private
    A-set : isSet A
    A-set = isFinSet→isSet finite

    component-sigma-set : isSet (Σ[ a ∈ A ] ST.∥ X a ∥₂)
    component-sigma-set = isSetΣ A-set (λ a → ST.squash₂)

  -- First truncate the fibers under an outer truncation, then remove that
  -- outer truncation: the base is a set and every truncated fiber is a set.
  indexed-components-iso :
    Iso ST.∥ Σ A X ∥₂ (Σ[ a ∈ A ] ST.∥ X a ∥₂)
  indexed-components-iso = compIso
    (ST.setSigmaIso {A = A} {B = X})
    (ST.setTruncIdempotentIso component-sigma-set)

  indexed-components-equiv :
    ST.∥ Σ A X ∥₂ ≃ (Σ[ a ∈ A ] ST.∥ X a ∥₂)
  indexed-components-equiv = isoToEquiv indexed-components-iso

  indexed-components-β : (a : A) (x : X a)
    → indexed-components-equiv .fst ST.∣ a , x ∣₂
      ≡ (a , ST.∣ x ∣₂)
  indexed-components-β a x = refl

  indexed-components-inverse-β : (a : A) (x : X a)
    → Iso.inv indexed-components-iso (a , ST.∣ x ∣₂)
      ≡ ST.∣ a , x ∣₂
  indexed-components-inverse-β a x = refl

  -- Actual paths between points in one fiber, not merely their truncations.
  -- The first coordinate of a total path lies in the contractible type a=a.
  -- Choosing its already-given center refl is not an enumeration choice.
  indexed-fiber-path-iso : (a : A) (x y : X a)
    → Iso (x ≡ y) (Path (Σ A X) (a , x) (a , y))
  indexed-fiber-path-iso a x y = compIso
    (invIso (Σ-contractFstIso
      {A = a ≡ a}
      {B = λ p → PathP (λ i → X (p i)) x y}
      (refl , A-set a a refl)))
    (ΣPathIsoPathΣ
      {A = λ i → A} {B = λ i a → X a}
      {x = a , x} {y = a , y})

  indexed-loop-equiv : (a : A) (x : X a)
    → (x ≡ x) ≃ Path (Σ A X) (a , x) (a , x)
  indexed-loop-equiv a x = isoToEquiv (indexed-fiber-path-iso a x x)

  -- The forward function is definitionally p ↦ (λ i → a , p i).
  -- This beta rule is essential when comparing actual identity 2-loops.
  indexed-loop-equiv-refl : (a : A) (x : X a)
    → indexed-loop-equiv a x .fst refl ≡ refl
  indexed-loop-equiv-refl a x = refl
