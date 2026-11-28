{-# OPTIONS --cubical --safe #-}
module FiniteHomSpaces where

-- Constructive finiteness of all hom-spaces of a Pi-finite groupoid.
-- The component equality is decided using its finite set of components.
-- In the positive branch only the proposition is descended from the merely
-- existing path; no connecting path is selected.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using
  (_≃_; compEquiv; fiber; invEq; invEquiv; secEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv; conjugatePathEquiv)
open import Cubical.Foundations.HLevels using (isGroupoidΣ; isSet→isGroupoid)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Properties using (uninhabEquiv)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; isFinSet→isSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSet→Discrete; isDecProp→isFinSet)
open import Cubical.Data.Sigma.Properties using (ΣPathTransport≃PathΣ)
open import Cubical.Functions.Fibration using (fiberCong; fiberEquiv)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)

module _ {ℓ : Level} {X : Type ℓ} (finite : PiFiniteGroupoid X) where

  finite-hom-space : (x y : X) → isFinSet (x ≡ y)
  finite-hom-space x y with isFinSet→Discrete
    (PiFiniteGroupoid.finite-components finite) (ST.∣ x ∣₂) (ST.∣ y ∣₂)
  ... | yes same-component =
    PT.rec isPropIsFinSet
      (λ p → subst (λ z → isFinSet (x ≡ z)) p
        (PiFiniteGroupoid.finite-loops finite x))
      (Iso.fun ST.PathIdTrunc₀Iso same-component)
  ... | no different-components =
    0 , PT.∣ uninhabEquiv
      (λ p → different-components (cong ST.∣_∣₂ p))
      (λ ()) ∣₁

-- This is the local closure needed for loop spaces of a dependent total
-- space.  Its fibers are actual finite sets, not merely truncated finite
-- data.  It supplies precisely the groupoid and all-hom-space parts of a
-- PiFiniteGroupoid on the total; finiteness of total components is separate.
module _ {ℓ : Level} {X : Type ℓ} (base-finite : PiFiniteGroupoid X)
  (F : X → FinSet ℓ) where

  FiniteHomTotal : Type ℓ
  FiniteHomTotal = Σ[ x ∈ X ] (F x .fst)

  finite-total-groupoid : isGroupoid FiniteHomTotal
  finite-total-groupoid = isGroupoidΣ
    (PiFiniteGroupoid.groupoid base-finite)
    (λ x → isSet→isGroupoid (isFinSet→isSet (F x .snd)))

  finite-total-hom-space : (u v : FiniteHomTotal) → isFinSet (u ≡ v)
  finite-total-hom-space u v = EquivPresIsFinSet
    (ΣPathTransport≃PathΣ u v)
    (isFinSetΣ
      ((u .fst ≡ v .fst) , finite-hom-space base-finite (u .fst) (v .fst))
      (λ p → _ , isFinSet≡ (F (v .fst))
        (subst (λ z → F z .fst) p (u .snd)) (v .snd)))

-- A useful concrete local consequence for a dependent total E = Σ B P.
-- At e = (b , x), a loop in E is the actual sigma type of a loop p in B
-- and a path subst P p x ≡ x in the actual fiber.  Thus its self-paths are
-- finite using only the supplied PiFinite2 and PiFiniteGroupoid structures.
module _ {ℓ : Level} {B : Type ℓ} (base-finite : PiFinite2 B)
  (P : B → Type ℓ) (fiber-finite : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  E : Type ℓ
  E = Σ B P

  e : E
  e = b , x

  LoopLift : (b ≡ b) → FinSet ℓ
  LoopLift p = (subst P p x ≡ x) ,
    finite-hom-space (fiber-finite b) (subst P p x) x

  LoopData : Type ℓ
  LoopData = FiniteHomTotal (PiFinite2.finite-loop-groupoids base-finite b)
    LoopLift

  loop-data≃total-loop : LoopData ≃ (e ≡ e)
  loop-data≃total-loop = ΣPathTransport≃PathΣ e e

  loop-data-at-refl : LoopData
  loop-data-at-refl = invEq loop-data≃total-loop refl

  finite-loop-data-double-loops : isFinSet
    (loop-data-at-refl ≡ loop-data-at-refl)
  finite-loop-data-double-loops = finite-total-hom-space
    (PiFinite2.finite-loop-groupoids base-finite b) LoopLift
    loop-data-at-refl loop-data-at-refl

  finite-total-double-loops : isFinSet (refl {x = e} ≡ refl)
  finite-total-double-loops = EquivPresIsFinSet
    (conjugatePathEquiv (secEq loop-data≃total-loop refl))
    (EquivPresIsFinSet (congEquiv loop-data≃total-loop)
      finite-loop-data-double-loops)

  total-loop-projection : (e ≡ e) → (b ≡ b)
  total-loop-projection = cong fst

  loop-fiber≃transport-path : (p : b ≡ b)
    → fiber total-loop-projection p ≃ (subst P p x ≡ x)
  loop-fiber≃transport-path p =
    compEquiv
      (pathToEquiv (fiberCong fst {a₀ = e} {a₁ = e} p))
      (compEquiv
        (congEquiv {x = (e , p)} {y = (e , refl)} (fiberEquiv P b))
        (compPathrEquiv (transportRefl x)))

  finite-total-loop-fiber : (p : b ≡ b)
    → isFinSet (fiber total-loop-projection p)
  finite-total-loop-fiber p = EquivPresIsFinSet
    (invEquiv (loop-fiber≃transport-path p))
    (finite-hom-space (fiber-finite b) (subst P p x) x)
