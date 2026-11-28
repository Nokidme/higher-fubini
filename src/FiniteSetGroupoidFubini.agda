{-# OPTIONS --cubical --safe #-}
module FiniteSetGroupoidFubini where

-- The structural part of finite-set Fubini.  Given a Pi-finite groupoid X
-- and a same-universe family of actual finite sets, this module constructs
-- the intrinsic Pi-finite groupoid structure on its dependent total space.
--
-- In particular, no component representative, loop, or enumeration is
-- selected.  Finiteness of total components is obtained from the actual
-- fibers of projection after set truncation; finiteness of total loop spaces
-- is supplied by the finite-hom-space construction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Functions.Fibration using (fiberEquiv)
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using
  (PiFiniteGroupoid; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard; sumFinite)
import RationalCounting as RC
import FiniteHomSpaces as FH
import FiniteTruncatedFibers as TF

module _ {ℓ : Level} {X : Type ℓ}
  (Xfin : PiFiniteGroupoid X) (F : X → FinSet ℓ) where

  Total : Type ℓ
  Total = Σ[ x ∈ X ] (F x .fst)

  projection : Total → X
  projection = fst

  -- A finite set remains finite after set truncation.  This is applied only
  -- to actual finite fibers and actual finite loop spaces below.
  truncate-finite-set : {A : Type ℓ} → isFinSet A → isFinSet ST.∥ A ∥₂
  truncate-finite-set fin = EquivPresIsFinSet
    (invEquiv (ST.setTruncIdempotent≃ (isFinSet→isSet fin))) fin

  -- The ordinary fiber of first projection over x is equivalent to the
  -- supplied actual finite fiber F x.
  projection-fiber≃fiber : (x : X) → fiber projection x ≃ (F x .fst)
  projection-fiber≃fiber x = fiberEquiv (λ y → F y .fst) x

  finite-projection-fiber : (x : X) → isFinSet (fiber projection x)
  finite-projection-fiber x = EquivPresIsFinSet
    (invEquiv (projection-fiber≃fiber x)) (F x .snd)

  finite-truncated-projection-fiber : (x : X)
    → isFinSet ST.∥ fiber projection x ∥₂
  finite-truncated-projection-fiber x =
    truncate-finite-set (finite-projection-fiber x)

  finite-truncated-base-loop : (x : X) → isFinSet ST.∥ x ≡ x ∥₂
  finite-truncated-base-loop x =
    truncate-finite-set (PiFiniteGroupoid.finite-loops Xfin x)

  -- This is the finite-component field for the actual dependent total space.
  finite-total-components : isFinSet ST.∥ Total ∥₂
  finite-total-components = TF.FiniteTruncatedTotalComponents projection
    (PiFiniteGroupoid.finite-components Xfin)
    finite-truncated-projection-fiber
    finite-truncated-base-loop

  total-groupoid : isGroupoid Total
  total-groupoid = FH.finite-total-groupoid Xfin F

  finite-total-hom-space : (u v : Total) → isFinSet (u ≡ v)
  finite-total-hom-space = FH.finite-total-hom-space Xfin F

  finite-total-loops : (u : Total) → isFinSet (u ≡ u)
  finite-total-loops u = finite-total-hom-space u u

  -- The promised intrinsic construction.  Its loop finiteness is about the
  -- actual self-path type of each total point, not a surrogate cardinality.
  total-pi-finite : PiFiniteGroupoid Total
  PiFiniteGroupoid.groupoid total-pi-finite = total-groupoid
  PiFiniteGroupoid.finite-components total-pi-finite = finite-total-components
  PiFiniteGroupoid.finite-loops total-pi-finite = finite-total-loops

  -- Public normal form for the desired finite-set Fubini mass.  This is
  -- deliberately only the statement at present: its future proof must
  -- identify each fiber of ST.map projection with the finite loop-action
  -- quotient and compare actual total loops with its stabilizers.
  fubini-summand : X → ℚ
  fubini-summand x = RC.r (fst (F x .snd))
    (loop-size Xfin x) (loop-size-positive Xfin x)

  fubini-rhs : ℚ
  fubini-rhs = sumFinite (PiFiniteGroupoid.finite-components Xfin)
    (ST.rec isSetℚ fubini-summand)

  FiniteSetFubiniStatement : Type
  FiniteSetFubiniStatement = hcard total-pi-finite ≡ fubini-rhs
