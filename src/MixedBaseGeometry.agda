{-# OPTIONS --cubical --safe #-}
module MixedBaseGeometry where

-- UNCHECKED DRAFT: main controls checking and acceptance.
-- Source APIs inspected against Cubical commit
-- d69d74c8da03c70325718f96d578d51b622e1dbf.
-- No compiler, browser, installation, old-source edit, or commit used.
-- No scalar mass is a premise of any geometric finiteness construction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
    using (_≃_; invEquiv; equivToIso; LiftEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ-swap-≃)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Rationals.Properties as Rat

open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import FiniteDescent using (cardOf-equiv)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (hcard2; hcard2-connected; hcard2-equivalence-invariant;
   hcard2-structure-independent; point-weight2;
   loop-component-count; loop-component-count-positive;
   identity-2-loop-count)
open import BasicCardinality using (one)
open import HigherFibration6 using
  (higher-fibration-theorem; higher-fibration-formula)
open import RationalReciprocal using (reciprocal-ratios)
import LowerCompatibility as LC
import RationalCounting as RC
import FibrationProblem as Original
import HigherC2 as HC
import HigherC2Checks as HCC
open import BAutFinite using
  (BAut; Lift₁; BAut-connected; BAut-finite-groupoid)
import BAutMonodromy as BM

-- Literal library BAut(Fin 2), with the actual lifted higher factor.
MixedBase : Type₁
MixedBase = BAut 2 × Lift₁ HC.K₂

mixed-point : MixedBase
mixed-point = BM.basepointBool , lift HC.base

LiftK₂ : Type₁
LiftK₂ = Lift₁ HC.K₂

lifted-K₂-point : LiftK₂
lifted-K₂-point = lift HC.base

-- Actual cross-universe lift equivalence.  The existing ua-based hcard2
-- invariance theorem is SAME-UNIVERSE: do not apply it directly to this e.
K₂-lift-equiv : HC.K₂ ≃ LiftK₂
K₂-lift-equiv = LiftEquiv

private
  set-trunc-equiv : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'}
    → A ≃ B → ST.∥ A ∥₂ ≃ ST.∥ B ∥₂
  set-trunc-equiv e = isoToEquiv (ST.setTruncIso (equivToIso e))

-- Keep the path-equivalence forward maps transparent, unlike the finite
-- witnesses below: cong lift takes refl to refl definitionally.
lifted-K₂-loop-equiv : (x : LiftK₂)
  → (lower x ≡ lower x) ≃ (x ≡ x)
lifted-K₂-loop-equiv x =
  congEquiv {x = lower x} {y = lower x} K₂-lift-equiv

-- INFERENCE RISK for main: target conversion uses only Lift record eta and
-- path eta, cong lift (cong lower p) = p.  It does not unfold a finite record.
lifted-K₂-double-loop-equiv : (x : LiftK₂) (p : x ≡ x)
  → (cong lower p ≡ cong lower p) ≃ (p ≡ p)
lifted-K₂-double-loop-equiv x p =
  congEquiv {x = cong lower p} {y = cong lower p}
    (lifted-K₂-loop-equiv x)

abstract
  lifted-K₂-connected : isContr ST.∥ LiftK₂ ∥₂
  lifted-K₂-connected = isOfHLevelRespectEquiv 0
    (set-trunc-equiv K₂-lift-equiv) HC.K₂-components-contractible

  -- Transfer every field using equivalences of ACTUAL spaces, across levels.
  -- In particular, no mass or loop-count equality is a record field.
  lifted-K₂-loop-finite : (x : LiftK₂) → PiFiniteGroupoid (x ≡ x)
  PiFiniteGroupoid.groupoid (lifted-K₂-loop-finite x) =
    isOfHLevelRespectEquiv 3 (lifted-K₂-loop-equiv x)
      (PiFiniteGroupoid.groupoid
        (PiFinite2.finite-loop-groupoids HC.K₂-finite (lower x)))
  PiFiniteGroupoid.finite-components (lifted-K₂-loop-finite x) =
    EquivPresIsFinSet (set-trunc-equiv (lifted-K₂-loop-equiv x))
      (PiFiniteGroupoid.finite-components
        (PiFinite2.finite-loop-groupoids HC.K₂-finite (lower x)))
  PiFiniteGroupoid.finite-loops (lifted-K₂-loop-finite x) p =
    EquivPresIsFinSet (lifted-K₂-double-loop-equiv x p)
      (PiFiniteGroupoid.finite-loops
        (PiFinite2.finite-loop-groupoids HC.K₂-finite (lower x))
        (cong lower p))

  lifted-K₂-finite : PiFinite2 LiftK₂
  PiFinite2.two-type lifted-K₂-finite =
    isOfHLevelRespectEquiv 4 K₂-lift-equiv
      (PiFinite2.two-type HC.K₂-finite)
  PiFinite2.finite-components lifted-K₂-finite =
    EquivPresIsFinSet (set-trunc-equiv K₂-lift-equiv)
      (PiFinite2.finite-components HC.K₂-finite)
  PiFinite2.finite-loop-groupoids lifted-K₂-finite = lifted-K₂-loop-finite

-- Count equalities work for ANY supplied target finite-2 witness; no
-- projection of the abstract lifted witness needs to normalize.
abstract
  lifted-K₂-loop-component-count-for : (fin : PiFinite2 LiftK₂) (x : LiftK₂)
    → loop-component-count fin x
      ≡ loop-component-count HC.K₂-finite (lower x)
  lifted-K₂-loop-component-count-for fin x =
    cardOf-equiv (invEquiv (set-trunc-equiv (lifted-K₂-loop-equiv x)))
      (PiFiniteGroupoid.finite-components
        (PiFinite2.finite-loop-groupoids fin x))
      (PiFiniteGroupoid.finite-components
        (PiFinite2.finite-loop-groupoids HC.K₂-finite (lower x)))

  lifted-K₂-identity-2-loop-count-for : (fin : PiFinite2 LiftK₂) (x : LiftK₂)
    → identity-2-loop-count fin x
      ≡ identity-2-loop-count HC.K₂-finite (lower x)
  lifted-K₂-identity-2-loop-count-for fin x =
    cardOf-equiv (invEquiv (lifted-K₂-double-loop-equiv x refl))
      (PiFiniteGroupoid.finite-loops
        (PiFinite2.finite-loop-groupoids fin x) refl)
      (PiFiniteGroupoid.finite-loops
        (PiFinite2.finite-loop-groupoids HC.K₂-finite (lower x)) refl)

private
  denominator-cong : (a : ℕ) {m n : ℕ} (mp : m > 0) (np : n > 0)
    → m ≡ n → RC.r a m mp ≡ RC.r a n np
  denominator-cong a mp np p =
    cong (λ (z : Σ[ k ∈ ℕ ] (k > 0)) → RC.r a (fst z) (snd z))
      (Σ≡Prop (λ _ → isProp≤) p)

abstract
  lifted-K₂-point-weight-for : (fin : PiFinite2 LiftK₂) (x : LiftK₂)
    → point-weight2 fin x ≡ point-weight2 HC.K₂-finite (lower x)
  lifted-K₂-point-weight-for fin x =
    cong (λ n → RC.r n (loop-component-count fin x)
        (loop-component-count-positive fin x))
      (lifted-K₂-identity-2-loop-count-for fin x)
    ∙ denominator-cong (identity-2-loop-count HC.K₂-finite (lower x))
        (loop-component-count-positive fin x)
        (loop-component-count-positive HC.K₂-finite (lower x))
        (lifted-K₂-loop-component-count-for fin x)

  -- Cross-universe cardinality transfer for this connected geometric factor.
  -- HCC.two and BM.two have the same closed quotient representative 2/1.
  -- This conversion is a small rational boundary, not a finite-witness refl.
  lifted-K₂-mass-for : (fin : PiFinite2 LiftK₂) → hcard2 fin ≡ BM.two
  lifted-K₂-mass-for fin =
    hcard2-connected fin lifted-K₂-point lifted-K₂-connected
    ∙ lifted-K₂-point-weight-for fin lifted-K₂-point
    ∙ sym (hcard2-connected HC.K₂-finite HC.base HC.K₂-components-contractible)
    ∙ HCC.K₂-base-mass

  lifted-K₂-mass : hcard2 lifted-K₂-finite ≡ BM.two
  lifted-K₂-mass = lifted-K₂-mass-for lifted-K₂-finite

  -- Connectedness is derived independently of cardinality, using the actual
  -- set-truncation/product isomorphism and the two connected factors.
  mixed-connected : isContr ST.∥ MixedBase ∥₂
  mixed-connected = isOfHLevelRetractFromIso 0 ST.setTruncOfProdIso
    (isOfHLevel× 0 (BAut-connected 2) lifted-K₂-connected)

-- Reverse the factors ONLY so the existing theorem has groupoid fibers.
-- This avoids introducing a general product-cardinality theorem.
ReversedMixedBase : Type₁
ReversedMixedBase = Σ LiftK₂ (λ _ → BAut 2)

private
  reversed-P : LiftK₂ → Type₁
  reversed-P _ = BAut 2

  reversed-fiber-finite : (x : LiftK₂) → PiFiniteGroupoid (reversed-P x)
  reversed-fiber-finite _ = BAut-finite-groupoid 2

abstract
  reversed-mixed-theorem :
    Original.FibrationConclusion lifted-K₂-finite lifted-K₂-point
      lifted-K₂-connected reversed-P reversed-fiber-finite
  reversed-mixed-theorem =
    higher-fibration-theorem lifted-K₂-finite lifted-K₂-point
      lifted-K₂-connected reversed-P reversed-fiber-finite

  reversed-mixed-finite : PiFinite2 ReversedMixedBase
  reversed-mixed-finite = fst reversed-mixed-theorem

  -- Derived hcard1 of the actual constant BAut2 groupoid fiber.
  BAut2-groupoid-mass : hcard (BAut-finite-groupoid 2) ≡ BM.half
  BAut2-groupoid-mass =
    sym (LC.hcard2-extends-hcard1 (BAut-finite-groupoid 2))
    ∙ BM.BAut2-cardinality-half

  reversed-mixed-formula-for : (fin : PiFinite2 ReversedMixedBase)
    → hcard2 fin
      ≡ Rat._·_ (hcard (BAut-finite-groupoid 2)) (hcard2 lifted-K₂-finite)
  reversed-mixed-formula-for fin =
    higher-fibration-formula lifted-K₂-finite lifted-K₂-point
      lifted-K₂-connected reversed-P reversed-fiber-finite fin

  reversed-mixed-mass-for : (fin : PiFinite2 ReversedMixedBase)
    → hcard2 fin ≡ one
  reversed-mixed-mass-for fin = reversed-mixed-formula-for fin
    ∙ cong₂ Rat._·_ BAut2-groupoid-mass lifted-K₂-mass
    ∙ reciprocal-ratios 1 2 BM.one-positive BM.two-positive

-- A literal sigma swap, not a claimed equivalence to a scalar surrogate.
mixed-to-reversed : MixedBase ≃ ReversedMixedBase
mixed-to-reversed = Σ-swap-≃

private
  -- Same transport term as the small legacy adapter; do not import its
  -- unrelated contractible-family cardinality development.
  finite2-along-equivalence : {ℓ : Level} {X Y : Type ℓ}
    → X ≃ Y → PiFinite2 Y → PiFinite2 X
  finite2-along-equivalence e fin = subst PiFinite2 (sym (ua e)) fin

abstract
  -- Reuse the accepted same-level transfer adapter for the entire record.
  mixed-finite : PiFinite2 MixedBase
  mixed-finite = finite2-along-equivalence mixed-to-reversed reversed-mixed-finite

  mixed-base-mass-for : (fin : PiFinite2 MixedBase) → hcard2 fin ≡ one
  mixed-base-mass-for fin =
    hcard2-equivalence-invariant mixed-to-reversed fin reversed-mixed-finite
    ∙ reversed-mixed-mass-for reversed-mixed-finite

  mixed-base-mass : hcard2 mixed-finite ≡ one
  mixed-base-mass = mixed-base-mass-for mixed-finite

-- Main defines MixedP x = BM.tautological (fst x) separately.  The literal
-- same-universe fibration application uses mixed-finite, mixed-point, and
-- mixed-connected above.  Its fiber at mixed-point is definitionally the
-- accepted lifted Bool fiber at BM.basepointBool.  See INTEGRATION-geometry.md.
