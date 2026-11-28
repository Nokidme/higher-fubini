{-# OPTIONS --cubical --safe #-}
module FiniteTruncatedFibers where

-- Constructive finiteness for fibers after set truncation.  The key point is
-- that the quotient relation on the truncated ordinary fiber is decidable:
-- its alternate form is a mere finite sigma of loop classes and equality
-- witnesses.  No representative of a component or of a path is selected.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool.Base using (Dec→Bool)
open import Cubical.Data.Bool.Properties using (Dec≃DecBool)
open import Cubical.Data.FinSet.Base using
  (isFinSet; isFinSet→isSet; isPropIsFinSet)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSet→Discrete; isDecProp→isFinSet;
   isFinSet→Dec∥∥)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSetTotal)
open import Cubical.Data.FinSet.Quotients using (isFinSetQuot)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.SetQuotients using (_/_)
open import Cubical.HITs.SetTruncation.Fibers
open import Cubical.Relation.Nullary using (Dec)
open import Cubical.Relation.Nullary.DecidablePropositions using
  (isDecProp; isDecPropRespectEquiv)
import Cubical.HITs.SetTruncation as ST

module _ {ℓX ℓY : Level} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) (y : Y)
  (finite-fiber : isFinSet ST.∥ fiber f y ∥₂)
  (finite-loops : isFinSet ST.∥ y ≡ y ∥₂) where

  -- The finite source of the alternative relation witness.  Its second
  -- coordinate is discrete because the truncated ordinary fiber is finite.
  FiniteTruncatedRelationWitness : (a b : ST.∥ fiber f y ∥₂) → isFinSet
    (Σ[ g ∈ ST.∥ y ≡ y ∥₂ ]
      ∣transport∣ f y g a ≡ b)
  FiniteTruncatedRelationWitness a b = isFinSetΣ
    (ST.∥ y ≡ y ∥₂ , finite-loops)
    (λ g → _ , isDecProp→isFinSet
      (isFinSet→isSet finite-fiber (∣transport∣ f y g a) b)
      (isFinSet→Discrete finite-fiber (∣transport∣ f y g a) b))

  -- Decidability comes only from finite search in that witness type, and
  -- is then transported across the pinned fiberRel1≃2 equivalence.
  FiniteTruncatedRelationDecidable :
    (a b : ST.∥ fiber f y ∥₂) → isDecProp (fiberRel f y a b)
  FiniteTruncatedRelationDecidable a b =
    isDecPropRespectEquiv (fiberRel1≃2 f y a b)
      (Dec→Bool d , Dec≃DecBool PT.isPropPropTrunc d)
    where
    d : Dec ∥ Σ[ g ∈ ST.∥ y ≡ y ∥₂ ] ∣transport∣ f y g a ≡ b ∥₁
    d = isFinSet→Dec∥∥ (FiniteTruncatedRelationWitness a b)

  FiniteTruncatedFiberQuotient : isFinSet
    (ST.∥ fiber f y ∥₂ / fiberRel f y)
  FiniteTruncatedFiberQuotient = isFinSetQuot
    (ST.∥ fiber f y ∥₂ , finite-fiber)
    (fiberRel f y)
    (isEquivRelFiberRel f y)
    FiniteTruncatedRelationDecidable

  -- Main local finite-kernel helper.
  FiniteTruncatedFiber : isFinSet
    (fiber (ST.map f) ST.∣ y ∣₂)
  FiniteTruncatedFiber = EquivPresIsFinSet
    (∥fiber∥₂/R≃fiber∥∥₂ f y)
    FiniteTruncatedFiberQuotient

-- If the base components and every actual truncated fiber are finite, then
-- the source components are finite.  The local loop hypothesis is retained
-- because it is exactly what makes the fibers of the truncated map finite
-- constructively.
module _ {ℓX ℓY : Level} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y)
  (finite-base : isFinSet ST.∥ Y ∥₂)
  (finite-fibers : (y : Y) → isFinSet ST.∥ fiber f y ∥₂)
  (finite-loops : (y : Y) → isFinSet ST.∥ y ≡ y ∥₂) where

  FiniteTruncatedFiberOverPoint : (y : Y) → isFinSet
    (fiber (ST.map f) ST.∣ y ∣₂)
  FiniteTruncatedFiberOverPoint y = FiniteTruncatedFiber f y
    (finite-fibers y) (finite-loops y)

  FiniteTruncatedFiberOverComponent : (z : ST.∥ Y ∥₂) → isFinSet
    (fiber (ST.map f) z)
  FiniteTruncatedFiberOverComponent = ST.elim
    (λ _ → isProp→isSet isPropIsFinSet)
    FiniteTruncatedFiberOverPoint

  FiniteTruncatedTotalComponents : isFinSet ST.∥ X ∥₂
  FiniteTruncatedTotalComponents = isFinSetTotal
    ST.∥ X ∥₂
    (ST.∥ Y ∥₂ , finite-base)
    (ST.map f)
    FiniteTruncatedFiberOverComponent
