{-# OPTIONS --cubical --safe #-}
module MixedHigherGeometry where

-- UNCHECKED DRAFT: source inspection only; main is the sole checker.
-- No compiler, browser, installation, public commit, or old-source edit was
-- used in preparing this file.  All theorem bodies below are candidate terms.
-- Nontrivial second homotopy is geometric, NOT inferred from any mass equation.
-- Required transparent companion interface:
--   MixedBase = BAut 2 × Lift₁ K₂
--   mixed-point = (BM.basepointBool , lift base)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; LiftEquiv; invEq; retEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.SetTruncation as ST
open import TwoFinite using (PiFinite2)
open import BAutFinite using (BAut; Lift₁)
import BAutMonodromy as BM
open import HigherC2Core using (K₂; base; ΩK₂; Ω²K₂; C₂≃Ω²K2)
open import HigherC2 using (B-is2Groupoid)
open import MixedBaseGeometry using
  (MixedBase; mixed-point; mixed-finite; mixed-connected)

-- Actual pointed loop types, without any truncation or cardinal surrogate.
ΩMixedBase : Type₁
ΩMixedBase = mixed-point ≡ mixed-point

Ω²MixedBase : Type₁
Ω²MixedBase = (refl {x = mixed-point}) ≡ refl

ΩLiftK₂ : Type₁
ΩLiftK₂ = (lift {j = ℓ-suc ℓ-zero} base) ≡ lift base

Ω²LiftK₂ : Type₁
Ω²LiftK₂ = (refl {x = lift {j = ℓ-suc ℓ-zero} base}) ≡ refl

-- The universe lift is an actual equivalence.  Congruence twice produces
-- its double-loop equivalence; the forward map computes to cong twice of lift.
lift-K₂-equiv : K₂ ≃ Lift₁ K₂
lift-K₂-equiv = LiftEquiv

lift-doubleloop-equiv : Ω²K₂ ≃ Ω²LiftK₂
lift-doubleloop-equiv =
  congEquiv {x = refl {x = base}} {y = refl}
    (congEquiv {x = base} {y = base} lift-K₂-equiv)

-- Keep the BAut point fixed while embedding the genuine K₂ factor.
mixed-K₂-inclusion : K₂ → MixedBase
mixed-K₂-inclusion k = BM.basepointBool , lift k

mixed-K₂-projection : MixedBase → K₂
mixed-K₂-projection x = lower (snd x)

mixed-K₂-retraction : (k : K₂)
  → mixed-K₂-projection (mixed-K₂-inclusion k) ≡ k
mixed-K₂-retraction k = refl

mixed-lifted-inclusion : Lift₁ K₂ → MixedBase
mixed-lifted-inclusion k = BM.basepointBool , k

mixed-lifted-doubleloop-inclusion : Ω²LiftK₂ → Ω²MixedBase
mixed-lifted-doubleloop-inclusion α =
  cong (λ (p : ΩLiftK₂) → cong mixed-lifted-inclusion p) α

-- These maps are explicitly double congruences of the inclusion and of
-- lower ∘ snd.  Their endpoints reduce to the respective reflexivity loops.
mixed-doubleloop-inclusion : Ω²K₂ → Ω²MixedBase
mixed-doubleloop-inclusion α =
  cong (λ (p : ΩK₂) → cong mixed-K₂-inclusion p) α

mixed-doubleloop-projection : Ω²MixedBase → Ω²K₂
mixed-doubleloop-projection α =
  cong (λ (p : ΩMixedBase) → cong mixed-K₂-projection p) α

mixed-doubleloop-lift-factorization : (α : Ω²K₂)
  → mixed-doubleloop-inclusion α
    ≡ mixed-lifted-doubleloop-inclusion (lift-doubleloop-equiv .fst α)
mixed-doubleloop-lift-factorization α = refl

-- This is only the projection-after-inclusion law.  The reverse composite
-- is not asserted, and no exact classification of π₁ or π₂ is required.
-- Computation is the small identity lower (snd (basepointBool , lift k)) = k,
-- not normalization of an EM equivalence or a finite-cardinality witness.
mixed-doubleloop-retraction : (α : Ω²K₂)
  → mixed-doubleloop-projection (mixed-doubleloop-inclusion α) ≡ α
mixed-doubleloop-retraction α = refl

mixed-doubleloop-inclusion-injective : (α β : Ω²K₂)
  → mixed-doubleloop-inclusion α ≡ mixed-doubleloop-inclusion β
  → α ≡ β
mixed-doubleloop-inclusion-injective α β p =
  sym (mixed-doubleloop-retraction α)
  ∙ cong mixed-doubleloop-projection p
  ∙ mixed-doubleloop-retraction β

-- Two actual double loops, obtained from the installed Bool equivalence.
K₂-doubleloop-false : Ω²K₂
K₂-doubleloop-false = C₂≃Ω²K2 .fst false

K₂-doubleloop-true : Ω²K₂
K₂-doubleloop-true = C₂≃Ω²K2 .fst true

private
  abstract
    -- Prove this for a variable equivalence so use at the EM equivalence
    -- does not normalize its large concrete inverse/retraction proof.
    bool-equivalence-separates : {ℓ : Level} {A : Type ℓ} (e : Bool ≃ A)
      → e .fst false ≡ e .fst true → ⊥
    bool-equivalence-separates e p = false≢true
      (sym (retEq e false) ∙ cong (invEq e) p ∙ retEq e true)

K₂-doubleloops-distinct : K₂-doubleloop-false ≡ K₂-doubleloop-true → ⊥
K₂-doubleloops-distinct p = bool-equivalence-separates C₂≃Ω²K2 p

mixed-doubleloop-false : Ω²MixedBase
mixed-doubleloop-false = mixed-doubleloop-inclusion K₂-doubleloop-false

mixed-doubleloop-true : Ω²MixedBase
mixed-doubleloop-true = mixed-doubleloop-inclusion K₂-doubleloop-true

mixed-doubleloops-distinct : mixed-doubleloop-false ≡ mixed-doubleloop-true → ⊥
mixed-doubleloops-distinct p = K₂-doubleloops-distinct
  (mixed-doubleloop-inclusion-injective K₂-doubleloop-false K₂-doubleloop-true p)

-- Setness is geometric 2-truncation data, not a numerical finiteness argument.
K₂-doubleloops-isSet : isSet Ω²K₂
K₂-doubleloops-isSet = B-is2Groupoid base base refl refl

mixed-doubleloops-isSet : isSet Ω²MixedBase
mixed-doubleloops-isSet =
  PiFinite2.two-type mixed-finite mixed-point mixed-point refl refl

-- Even after taking the set of double-loop components, these remain distinct.
-- This additionally exposes genuine π₂ nontriviality without classifying it.
mixed-doubleloop-class-distinct :
  ST.∣ mixed-doubleloop-false ∣₂ ≡ ST.∣ mixed-doubleloop-true ∣₂ → ⊥
mixed-doubleloop-class-distinct p = mixed-doubleloops-distinct
  (cong (ST.rec mixed-doubleloops-isSet (λ α → α)) p)

mixedbase-not-groupoid : isGroupoid MixedBase → ⊥
mixedbase-not-groupoid h = mixed-doubleloops-distinct
  (h mixed-point mixed-point refl refl mixed-doubleloop-false mixed-doubleloop-true)

-- Optional π₁ guard, independently projecting to BM's ACTUAL swap class.
-- Distinct names avoid collision with MixedMonodromy.mixed-swap-loop.
mixed-firstfactor-inclusion : BAut 2 → MixedBase
mixed-firstfactor-inclusion x = x , lift base

mixed-firstfactor-swap-loop : ΩMixedBase
mixed-firstfactor-swap-loop = cong mixed-firstfactor-inclusion BM.swap-loop

mixed-loopclass-first-projection : ST.∥ ΩMixedBase ∥₂
  → ST.∥ BM.basepointBool ≡ BM.basepointBool ∥₂
mixed-loopclass-first-projection =
  ST.map (λ (p : ΩMixedBase) → cong fst p)

mixed-firstfactor-swap-class-nonidentity :
  ST.∣ mixed-firstfactor-swap-loop ∣₂ ≡ ST.∣ refl ∣₂ → ⊥
mixed-firstfactor-swap-class-nonidentity p = BM.swap-class-nonidentity
  (cong mixed-loopclass-first-projection p)

mixed-firstfactor-swap-loop-nonidentity : mixed-firstfactor-swap-loop ≡ refl → ⊥
mixed-firstfactor-swap-loop-nonidentity p =
  mixed-firstfactor-swap-class-nonidentity (cong ST.∣_∣₂ p)

mixedbase-not-set : isSet MixedBase → ⊥
mixedbase-not-set h = mixed-firstfactor-swap-loop-nonidentity
  (h mixed-point mixed-point mixed-firstfactor-swap-loop refl)
