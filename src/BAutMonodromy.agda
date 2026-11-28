{-# OPTIONS --cubical --safe #-}
module BAutMonodromy where

-- UNCHECKED DRAFT: no compiler, browser, or AgdaLab session was used here.
-- Acceptance of this file and BAutFinite must be performed serially by main.
-- The total mass is derived from HigherFibration6, NOT from total ≃ Unit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Properties using (·-identityʳ)
open import Cubical.Data.Nat.Order using (_>_; suc-≤-suc; zero-≤)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Data.Bool.Properties using
  (isSetBool; false≢true; notEquiv; notnot)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isPropIsFinSet; card)
open import Cubical.Data.FinSet.Properties using (isFinSetBool)
open import Cubical.Data.Fin.LehmerCode using (factorial)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2)
open import BasicCardinality using (one)
open import RationalReciprocal using (reciprocal-ratios)
open import ActionWeights using (reciprocal-cong)
open import HigherFibration6 using (higher-fibration-theorem; higher-fibration-formula)
open import ActionGroupoid using (Action; act)
import FibrationProblem as Original
import RationalCounting as RC
import ComponentMonodromy as CM
import MonodromyAction as MA
open import BAutFinite public

TautologicalTotal : ℕ → Type₁
TautologicalTotal n = Σ (BAut n) (tautological {n = n})

-- This generic n interface includes total finiteness, but specializes below
-- only to n=2.  Universe equality is literal: BAut n and every fiber are Type₁.
abstract
  tautological-theorem : (n : ℕ) (b : BAut n)
    → Original.FibrationConclusion (BAut-finite2 n) b (BAut-connected n)
        (tautological {n = n}) (tautological-finite {n = n})
  tautological-theorem n b = higher-fibration-theorem (BAut-finite2 n) b
    (BAut-connected n) tautological tautological-finite

  tautological-total-finite : (n : ℕ) (b : BAut n)
    → PiFinite2 (TautologicalTotal n)
  tautological-total-finite n b = fst (tautological-theorem n b)

  tautological-formula-for : {n : ℕ} (b : BAut n)
    (t : PiFinite2 (TautologicalTotal n))
    → hcard2 t ≡ Rat._·_ (hcard (tautological-finite b)) (hcard2 (BAut-finite2 n))
  tautological-formula-for {n = n} b t =
    higher-fibration-formula (BAut-finite2 n) b (BAut-connected n)
      tautological tautological-finite t

-- A concrete Bool representative of the SAME library BAut(Fin 2).
-- cardBool is merely the first projection of the library's isFinSetBool.
bool-finite-set : FinSet ℓ-zero
bool-finite-set = Bool , isFinSetBool

cardBool : card bool-finite-set ≡ 2
cardBool = refl

basepointBool : BAut 2
basepointBool = bool-finite-set , cardBool

two-positive : 2 > 0
two-positive = suc-≤-suc zero-≤

two : ℚ
two = RC.r 2 1 one-positive

half : ℚ
half = RC.r 1 2 two-positive

-- Small arithmetic boundary, proved using Nat's unit law rather than refl
-- on a large transferred finite witness.
factorial-two : factorial 2 ≡ 2
factorial-two = cong (Nat._·_ 2) (·-identityʳ 1) ∙ ·-identityʳ 2

abstract
  BAut2-loop-count : (g : isFinSet (basepointBool ≡ basepointBool)) → fst g ≡ 2
  BAut2-loop-count g = BAut-loop-count basepointBool g ∙ factorial-two

  BAut2-cardinality-half : hcard2 (BAut-finite2 2) ≡ half
  BAut2-cardinality-half = BAut-base-cardinality basepointBool
    ∙ reciprocal-cong (factorial-positive 2) two-positive factorial-two

  tautological2-cardinality-two : hcard (tautological-finite basepointBool) ≡ two
  tautological2-cardinality-two = tautological-cardinality basepointBool

-- This is the ACTUAL dependent sum, not a surrogate action quotient.
total2-finite : PiFinite2 (TautologicalTotal 2)
total2-finite = tautological-total-finite 2 basepointBool

abstract
  total2-symbolic-mass-for : (t : PiFinite2 (TautologicalTotal 2))
    → hcard2 t ≡ Rat._·_ two half
  total2-symbolic-mass-for t = tautological-formula-for basepointBool t
    ∙ cong₂ Rat._·_ tautological2-cardinality-two BAut2-cardinality-half

  total2-mass-one-for : (t : PiFinite2 (TautologicalTotal 2)) → hcard2 t ≡ one
  total2-mass-one-for t = total2-symbolic-mass-for t
    ∙ reciprocal-ratios 2 1 two-positive one-positive

  total2-mass-one : hcard2 total2-finite ≡ one
  total2-mass-one = total2-mass-one-for total2-finite

-- Actual swapping permutation path.  Keeping both Sigma coordinates explicit
-- makes its carrier path definitionally ua notEquiv, without any assertion
-- about normalization of path-equivalence or finite-witness machinery.
swap-finite-set : bool-finite-set ≡ bool-finite-set
swap-finite-set i .fst = ua notEquiv i
swap-finite-set i .snd =
  isProp→PathP {B = λ j → isFinSet (ua notEquiv j)}
    (λ _ → isPropIsFinSet) isFinSetBool isFinSetBool i

swap-loop : basepointBool ≡ basepointBool
swap-loop i .fst = swap-finite-set i
swap-loop i .snd =
  isProp→PathP {B = λ j → card (swap-finite-set j) ≡ 2}
    (λ _ → isSetℕ _ _) cardBool cardBool i

FiberComponents₂ : Type₁
FiberComponents₂ = ST.∥ tautological basepointBool ∥₂

fiber-component : Bool → FiberComponents₂
fiber-component b = ST.∣ lift b ∣₂

fiber-monodromy : ST.∥ basepointBool ≡ basepointBool ∥₂
  → FiberComponents₂ → FiberComponents₂
fiber-monodromy = CM.monodromy (tautological {n = 2})
  tautological-finite basepointBool

-- Also expose the left Action API used by the fibration proof.  Its inverse
-- convention matters: the proof below separately handles sym swap-loop.
fiber-component-action : Action (MA.fundamental-group basepointBool) FiberComponents₂
fiber-component-action = MA.component-action (tautological {n = 2})
  tautological-finite basepointBool

abstract
  swap-transport : (b : Bool)
    → subst tautological swap-loop (lift b) ≡ lift (not b)
  swap-transport b =
    substCommSlice carrier tautological (λ _ x → lift x) swap-loop b
    ∙ cong lift (uaβ notEquiv b)

  swap-inverse-transport : (b : Bool)
    → subst tautological (sym swap-loop) (lift b) ≡ lift (not b)
  swap-inverse-transport b =
    cong (subst tautological (sym swap-loop))
      (sym (swap-transport (not b) ∙ cong lift (notnot b)))
    ∙ subst⁻Subst tautological swap-loop (lift (not b))

  swap-components : (b : Bool)
    → subst (λ X → ST.∥ tautological X ∥₂) swap-loop (fiber-component b)
      ≡ fiber-component (not b)
  swap-components b =
    substCommSlice tautological (λ X → ST.∥ tautological X ∥₂)
      (λ _ x → ST.∣ x ∣₂) swap-loop (lift b)
    ∙ cong ST.∣_∣₂ (swap-transport b)

  swap-monodromy : (b : Bool)
    → fiber-monodromy ST.∣ swap-loop ∣₂ (fiber-component b)
      ≡ fiber-component (not b)
  swap-monodromy b = swap-components b

  swap-component-action : (b : Bool)
    → act fiber-component-action ST.∣ swap-loop ∣₂ (fiber-component b)
      ≡ fiber-component (not b)
  swap-component-action b =
    substCommSlice tautological (λ X → ST.∥ tautological X ∥₂)
      (λ _ x → ST.∣ x ∣₂) (sym swap-loop) (lift b)
    ∙ cong ST.∣_∣₂ (swap-inverse-transport b)

-- Distinctness is proved on the COMPONENTS themselves, not only on Bool.
forget-component : FiberComponents₂ → Bool
forget-component = ST.rec isSetBool lower

fiber-components-distinct : fiber-component false ≡ fiber-component true → ⊥
fiber-components-distinct p = false≢true (cong forget-component p)

abstract
  swap-monodromy-nontrivial :
    fiber-monodromy ST.∣ swap-loop ∣₂ (fiber-component false)
      ≡ fiber-component false → ⊥
  swap-monodromy-nontrivial p =
    fiber-components-distinct (sym p ∙ swap-monodromy false)

  swap-component-action-nontrivial :
    act fiber-component-action ST.∣ swap-loop ∣₂ (fiber-component false)
      ≡ fiber-component false → ⊥
  swap-component-action-nontrivial p =
    fiber-components-distinct (sym p ∙ swap-component-action false)

  swap-class-nonidentity : ST.∣ swap-loop ∣₂ ≡ ST.∣ refl ∣₂ → ⊥
  swap-class-nonidentity p = swap-monodromy-nontrivial
    (cong (λ g → fiber-monodromy g (fiber-component false)) p
      ∙ CM.monodromy-identity (tautological {n = 2})
          tautological-finite basepointBool (fiber-component false))

  swap-loop-nonidentity : swap-loop ≡ refl → ⊥
  swap-loop-nonidentity p = swap-class-nonidentity (cong ST.∣_∣₂ p)

  BAut2-not-set : isSet (BAut 2) → ⊥
  BAut2-not-set h = swap-loop-nonidentity
    (h basepointBool basepointBool swap-loop refl)
