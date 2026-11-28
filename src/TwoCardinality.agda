{-# OPTIONS --cubical --safe #-}
module TwoCardinality where

-- The rational weight of a point of a finite 2-type is formed from its loop
-- groupoid itself: its numerator counts identity 2-loops and its denominator
-- counts loop components.  No numerical mass formula is a field of the
-- finite-2-type structure.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using (PiFiniteGroupoid; loop-size-positive)
open import GroupoidCardinality using (sumFinite; ℚAdd)
open import RationalCounting as RC using (r)
open import FiniteEvaluation using (finiteSum-singleton)
open import TwoFinite

module _ {ℓ : Level} {X : Type ℓ} (fin : PiFinite2 X) where
  private
    loop-fin : (x : X) → PiFiniteGroupoid (x ≡ x)
    loop-fin = PiFinite2.finite-loop-groupoids fin

  -- Number of connected components of the loop groupoid at x.
  loop-component-count : X → ℕ
  loop-component-count x = fst (PiFiniteGroupoid.finite-components (loop-fin x))

  loop-component-count-positive : (x : X) → loop-component-count x > 0
  loop-component-count-positive x =
    isInhab→card>0 (_ , PiFiniteGroupoid.finite-components (loop-fin x))
      ∣ ST.∣ refl ∣₂ ∣₁

  -- Number of 2-loops at the identity loop at x.
  identity-2-loop-count : X → ℕ
  identity-2-loop-count x = fst (PiFiniteGroupoid.finite-loops (loop-fin x) refl)

  identity-2-loop-count-positive : (x : X) → identity-2-loop-count x > 0
  identity-2-loop-count-positive x = loop-size-positive (loop-fin x) refl

  point-weight2 : X → ℚ
  point-weight2 x = RC.r (identity-2-loop-count x)
    (loop-component-count x) (loop-component-count-positive x)

  -- This uses set-truncation recursion, so no representative of a connected
  -- component is selected.
  component-weight2 : ST.∥ X ∥₂ → ℚ
  component-weight2 = ST.rec isSetℚ point-weight2

  component-weight2-β : (x : X) → component-weight2 ST.∣ x ∣₂ ≡ point-weight2 x
  component-weight2-β x = refl

  hcard2 : ℚ
  hcard2 = sumFinite (PiFinite2.finite-components fin) component-weight2

hcard2-structure-independent : {ℓ : Level} {X : Type ℓ}
  → (f g : PiFinite2 X) → hcard2 f ≡ hcard2 g
hcard2-structure-independent f g = cong hcard2 (piFinite2-isProp f g)

hcard2-equivalence-invariant : {ℓ : Level} {X Y : Type ℓ}
  → X ≃ Y → (f : PiFinite2 X) (g : PiFinite2 Y)
  → hcard2 f ≡ hcard2 g
hcard2-equivalence-invariant {X = X} e f g =
  J (λ Y p → (g : PiFinite2 Y) → hcard2 f ≡ hcard2 g)
    (hcard2-structure-independent f) (ua e) g

-- This is the pointed connected formula in the form supplied directly by
-- Cubical connectedness at level 2: the set of connected components is
-- contractible.  The right side unfolds to
-- | refl = refl | / | ST.∥ x ≡ x ∥₂ |.
hcard2-connected : {ℓ : Level} {X : Type ℓ}
  → (fin : PiFinite2 X) → (x : X) → isContr ST.∥ X ∥₂
  → hcard2 fin ≡ point-weight2 fin x
hcard2-connected fin x components-contr =
  finiteSum-singleton ℚAdd (PiFinite2.finite-components fin)
    components-contr (component-weight2 fin)
  ∙ cong (component-weight2 fin)
      (snd components-contr ST.∣ x ∣₂)
  ∙ component-weight2-β fin x
