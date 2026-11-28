{-# OPTIONS --cubical --safe #-}
module GroupoidCardinality where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_; +Assoc; +IdR; +Comm)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Algebra.CommMonoid.Base
open import FiniteGroupoid
import FiniteSums as FS
open import BigSumReindex using (commMonoid-bigSum-reindex)

ℚAdd : CommMonoid ℓ-zero
ℚAdd = makeCommMonoid [ pos 0 / (1+ 0) ] _+_ isSetℚ +Assoc +IdR +Comm
sumFinite : {ℓ : Level} {A : Type ℓ} → isFinSet A → (A → ℚ) → ℚ
sumFinite = FS.weightedSum ℚAdd (commMonoid-bigSum-reindex ℚAdd)

-- Standard intrinsic finite 1-type cardinality. The mass formula is NOT
-- installed as its definition: every summand uses the actual loop space.
hcard : {ℓ : Level} {X : Type ℓ} → PiFiniteGroupoid X → ℚ
hcard fin = sumFinite (PiFiniteGroupoid.finite-components fin) (component-weight fin)

finite-groupoid-structure-isProp : {ℓ : Level} {X : Type ℓ}
  → isProp (PiFiniteGroupoid X)
PiFiniteGroupoid.groupoid (finite-groupoid-structure-isProp f g i) =
  isPropIsGroupoid (PiFiniteGroupoid.groupoid f) (PiFiniteGroupoid.groupoid g) i
PiFiniteGroupoid.finite-components (finite-groupoid-structure-isProp f g i) =
  isPropIsFinSet (PiFiniteGroupoid.finite-components f) (PiFiniteGroupoid.finite-components g) i
PiFiniteGroupoid.finite-loops (finite-groupoid-structure-isProp f g i) x =
  isPropIsFinSet (PiFiniteGroupoid.finite-loops f x) (PiFiniteGroupoid.finite-loops g x) i

hcard-structure-independent : {ℓ : Level} {X : Type ℓ}
  → (f g : PiFiniteGroupoid X) → hcard f ≡ hcard g
hcard-structure-independent f g = cong hcard (finite-groupoid-structure-isProp f g)
-- Numerical action-groupoid mass and fibration formulas remain separate goals.

hcard-equivalence-invariant : {ℓ : Level} {X Y : Type ℓ}
  → X ≃ Y → (f : PiFiniteGroupoid X) (g : PiFiniteGroupoid Y)
  → hcard f ≡ hcard g
hcard-equivalence-invariant {X = X} e f g =
  J (λ Y p → (g : PiFiniteGroupoid Y) → hcard f ≡ hcard g)
    (hcard-structure-independent f) (ua e) g
