{-# OPTIONS --cubical --safe #-}
module TwoFinite where

-- Intrinsic finiteness data for a finite homotopy 2-type.  The loop space
-- at every point is required to be a genuine PiFiniteGroupoid; in particular,
-- this is not a numerical cardinality assumption.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.FinSet.Base
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid

record PiFinite2 {ℓ : Level} (X : Type ℓ) : Type ℓ where
  field
    two-type : is2Groupoid X
    finite-components : isFinSet ST.∥ X ∥₂
    finite-loop-groupoids : (x : X) → PiFiniteGroupoid (x ≡ x)

-- We keep this proof local, so the proof-irrelevance of the new structure
-- does not depend on a particular name exported by the older layer.
piFiniteGroupoid-isProp : {ℓ : Level} {X : Type ℓ}
  → isProp (PiFiniteGroupoid X)
PiFiniteGroupoid.groupoid (piFiniteGroupoid-isProp f g i) =
  isPropIsGroupoid (PiFiniteGroupoid.groupoid f) (PiFiniteGroupoid.groupoid g) i
PiFiniteGroupoid.finite-components (piFiniteGroupoid-isProp f g i) =
  isPropIsFinSet (PiFiniteGroupoid.finite-components f)
    (PiFiniteGroupoid.finite-components g) i
PiFiniteGroupoid.finite-loops (piFiniteGroupoid-isProp f g i) x =
  isPropIsFinSet (PiFiniteGroupoid.finite-loops f x)
    (PiFiniteGroupoid.finite-loops g x) i

piFinite2-isProp : {ℓ : Level} {X : Type ℓ} → isProp (PiFinite2 X)
PiFinite2.two-type (piFinite2-isProp f g i) =
  isPropIs2Groupoid (PiFinite2.two-type f) (PiFinite2.two-type g) i
PiFinite2.finite-components (piFinite2-isProp f g i) =
  isPropIsFinSet (PiFinite2.finite-components f)
    (PiFinite2.finite-components g) i
PiFinite2.finite-loop-groupoids (piFinite2-isProp f g i) x =
  piFiniteGroupoid-isProp (PiFinite2.finite-loop-groupoids f x)
    (PiFinite2.finite-loop-groupoids g x) i
