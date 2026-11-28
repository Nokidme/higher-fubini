{-# OPTIONS --cubical --safe #-}
module MixedMonodromy where

-- New draft; main must check this source before declaring acceptance.
-- The actual total is over BAut(Fin 2) × Lift K(C₂,2), not a scalar example.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import HigherFibration6 using (higher-fibration-theorem; higher-fibration-formula)
open import BasicCardinality using (one)
import FibrationProblem as Original
import ComponentMonodromy as CM
import MonodromyAction as MA
open import ActionGroupoid using (Action; act)
import BAutMonodromy as BM
open import BAutFinite using (tautological; tautological-finite)
open import MixedBaseGeometry

MixedP : MixedBase → Type₁
MixedP x = tautological (fst x)

mixed-fibers-finite : (x : MixedBase) → PiFiniteGroupoid (MixedP x)
mixed-fibers-finite x = tautological-finite (fst x)

MixedTotal : Type₁
MixedTotal = Σ MixedBase MixedP

abstract
  mixed-theorem : Original.FibrationConclusion mixed-finite mixed-point
    mixed-connected MixedP mixed-fibers-finite
  mixed-theorem = higher-fibration-theorem mixed-finite mixed-point
    mixed-connected MixedP mixed-fibers-finite

  mixed-total-finite : PiFinite2 MixedTotal
  mixed-total-finite = fst mixed-theorem

  mixed-fiber-mass : hcard (mixed-fibers-finite mixed-point) ≡ BM.two
  mixed-fiber-mass = BM.tautological2-cardinality-two

  mixed-symbolic-mass-for : (t : PiFinite2 MixedTotal)
    → hcard2 t ≡ Rat._·_ BM.two one
  mixed-symbolic-mass-for t = higher-fibration-formula mixed-finite mixed-point
    mixed-connected MixedP mixed-fibers-finite t
    ∙ cong₂ Rat._·_ mixed-fiber-mass mixed-base-mass

  mixed-total-mass-two-for : (t : PiFinite2 MixedTotal) → hcard2 t ≡ BM.two
  mixed-total-mass-two-for t = mixed-symbolic-mass-for t ∙ Rat.·IdR BM.two

  mixed-total-mass-two : hcard2 mixed-total-finite ≡ BM.two
  mixed-total-mass-two = mixed-total-mass-two-for mixed-total-finite

-- The higher coordinate stays fixed along this genuinely nonidentity loop.
mixed-swap-loop : mixed-point ≡ mixed-point
mixed-swap-loop i = BM.swap-loop i , snd mixed-point

MixedFiberComponents : Type₁
MixedFiberComponents = ST.∥ MixedP mixed-point ∥₂

mixed-fiber-component : Bool → MixedFiberComponents
mixed-fiber-component b = ST.∣ lift b ∣₂

mixed-fiber-monodromy : ST.∥ mixed-point ≡ mixed-point ∥₂
  → MixedFiberComponents → MixedFiberComponents
mixed-fiber-monodromy = CM.monodromy MixedP mixed-fibers-finite mixed-point

mixed-fiber-action : Action (MA.fundamental-group mixed-point) MixedFiberComponents
mixed-fiber-action = MA.component-action MixedP mixed-fibers-finite mixed-point

abstract
  mixed-swap-transport : (b : Bool)
    → subst MixedP mixed-swap-loop (lift b) ≡ lift (not b)
  mixed-swap-transport = BM.swap-transport

  mixed-swap-monodromy : (b : Bool)
    → mixed-fiber-monodromy ST.∣ mixed-swap-loop ∣₂ (mixed-fiber-component b)
      ≡ mixed-fiber-component (not b)
  mixed-swap-monodromy = BM.swap-monodromy

  mixed-swap-action : (b : Bool)
    → act mixed-fiber-action ST.∣ mixed-swap-loop ∣₂ (mixed-fiber-component b)
      ≡ mixed-fiber-component (not b)
  mixed-swap-action = BM.swap-component-action

mixed-fiber-components-distinct : mixed-fiber-component false ≡ mixed-fiber-component true → ⊥
mixed-fiber-components-distinct = BM.fiber-components-distinct

abstract
  mixed-monodromy-nontrivial :
    mixed-fiber-monodromy ST.∣ mixed-swap-loop ∣₂ (mixed-fiber-component false)
      ≡ mixed-fiber-component false → ⊥
  mixed-monodromy-nontrivial p = mixed-fiber-components-distinct
    (sym p ∙ mixed-swap-monodromy false)

  mixed-action-nontrivial :
    act mixed-fiber-action ST.∣ mixed-swap-loop ∣₂ (mixed-fiber-component false)
      ≡ mixed-fiber-component false → ⊥
  mixed-action-nontrivial p = mixed-fiber-components-distinct
    (sym p ∙ mixed-swap-action false)
