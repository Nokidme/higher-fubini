{-# OPTIONS --cubical --safe #-}
module GenericChecks where

-- Regressions quantify over the dimension index and use the closed general
-- theorem packet, including its constructed total-finiteness witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Unit using (Unit; isContrUnit)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSetUnit; isFinSetFin)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericRational
open import GenericCardinality
open import GenericDimensionStability
open import GenericFubiniInterface
open import GeneralFubini
open import OpaqueRationalSums using (qsum; qsum-β; qsum-empty)
open import WeightedFiniteFubini using (qsum-equiv)
open import FiniteEvaluation using (finiteSum-Bool)
open import GroupoidCardinality using (ℚAdd)
import RationalCounting as RC

unit-mass-one : (n : ℕ) (f : PF n Unit) → hcardN n f ≡ qone
unit-mass-one n f = hcardN-contractible n f isContrUnit

bool-mass-two : (n : ℕ) (f : PF n Bool) → hcardN n f ≡ natℚ 2
bool-mass-two n f = hcardN-finite-set n f isFinSetBool

heterogeneous-fibers : Bool → Type₀
heterogeneous-fibers false = Unit
heterogeneous-fibers true = Bool

heterogeneous-finite-set : (b : Bool) → isFinSet (heterogeneous-fibers b)
heterogeneous-finite-set false = isFinSetUnit
heterogeneous-finite-set true = isFinSetBool

bool-base : (k : ℕ) → PF (suc k) Bool
bool-base k = PF-finite-set (suc k) isFinSetBool

heterogeneous-finite : (k : ℕ) (b : Bool) → PF k (heterogeneous-fibers b)
heterogeneous-finite k b = PF-finite-set k (heterogeneous-finite-set b)

HeterogeneousTotal : Type₀
HeterogeneousTotal = Σ Bool heterogeneous-fibers

heterogeneous-theorem : (k : ℕ)
  → FubiniConclusion k (bool-base k) heterogeneous-fibers (heterogeneous-finite k)
heterogeneous-theorem k = general-dependent-sum-theorem k
  (bool-base k) heterogeneous-fibers (heterogeneous-finite k)

heterogeneous-total-finite : (k : ℕ) → PF (suc k) HeterogeneousTotal
heterogeneous-total-finite k = fst (heterogeneous-theorem k)

heterogeneous-RHS : ℕ → ℚ
heterogeneous-RHS k = fubiniRHS k (bool-base k) heterogeneous-fibers
  (heterogeneous-finite k)

private
  bool-components-sum : (p : isFinSet ST.∥ Bool ∥₂) (f : ST.∥ Bool ∥₂ → ℚ)
    → qsum (_ , p) f ≡ Rat._+_ (f ST.∣ false ∣₂) (f ST.∣ true ∣₂)
  bool-components-sum p f =
    qsum-equiv (isoToEquiv (invIso (ST.setTruncIdempotentIso isSetBool)))
      isFinSetBool p f
    ∙ qsum-β (Bool , isFinSetBool) (λ b → f ST.∣ b ∣₂)
    ∙ finiteSum-Bool ℚAdd isFinSetBool (λ b → f ST.∣ b ∣₂)

heterogeneous-fiber-mass : (k : ℕ) (b : Bool)
  → hcardN k (heterogeneous-finite k b)
    ≡ natℚ (fst (heterogeneous-finite-set b))
heterogeneous-fiber-mass k b = hcardN-finite-set k
  (heterogeneous-finite k b) (heterogeneous-finite-set b)

heterogeneous-summand : (k : ℕ) (b : Bool)
  → Rat._·_
      (fiberMass k (bool-base k) heterogeneous-fibers (heterogeneous-finite k) ST.∣ b ∣₂)
      (componentWeightN {n = k} (bool-base k) ST.∣ b ∣₂)
    ≡ natℚ (fst (heterogeneous-finite-set b))
heterogeneous-summand k b = cong₂ Rat._·_
    (heterogeneous-fiber-mass k b)
    (pointWeightN-finite-set {n = k} (bool-base k) isFinSetBool b)
  ∙ Rat.·IdR _

heterogeneous-rhs-three : (k : ℕ) → heterogeneous-RHS k ≡ natℚ 3
heterogeneous-rhs-three k =
  bool-components-sum (PF-components {n = suc k} (bool-base k))
    (λ c → Rat._·_
      (fiberMass k (bool-base k) heterogeneous-fibers (heterogeneous-finite k) c)
      (componentWeightN {n = k} (bool-base k) c))
  ∙ cong₂ Rat._+_ (heterogeneous-summand k false) (heterogeneous-summand k true)
  ∙ RC.r-add 1 2 1 (suc-≤-suc zero-≤)

heterogeneous-total-mass-three : (k : ℕ)
  → hcardN (suc k) (heterogeneous-total-finite k) ≡ natℚ 3
heterogeneous-total-mass-three k = snd (heterogeneous-theorem k)
  ∙ heterogeneous-rhs-three k

heterogeneous-total-mass-three-for : (k : ℕ) (f : PF (suc k) HeterogeneousTotal)
  → hcardN (suc k) f ≡ natℚ 3
heterogeneous-total-mass-three-for k f = general-dependent-sum-formula k
  (bool-base k) heterogeneous-fibers (heterogeneous-finite k) f
  ∙ heterogeneous-rhs-three k

empty-base : (k : ℕ) → PF (suc k) ⊥
empty-base k = PF-finite-set (suc k) (isFinSetFin {n = 0})

empty-fibers : ⊥ → Type₀
empty-fibers _ = Unit

empty-finite : (k : ℕ) (b : ⊥) → PF k (empty-fibers b)
empty-finite k ()

EmptyTotal : Type₀
EmptyTotal = Σ ⊥ empty-fibers

empty-theorem : (k : ℕ)
  → FubiniConclusion k (empty-base k) empty-fibers (empty-finite k)
empty-theorem k = general-dependent-sum-theorem k
  (empty-base k) empty-fibers (empty-finite k)

empty-total-finite : (k : ℕ) → PF (suc k) EmptyTotal
empty-total-finite k = fst (empty-theorem k)

empty-rhs-zero : (k : ℕ)
  → fubiniRHS k (empty-base k) empty-fibers (empty-finite k) ≡ qzero
empty-rhs-zero k = qsum-empty (_ , PF-components {n = suc k} (empty-base k))
  (ST.rec (isProp→isSet isProp⊥) (λ x → x))
  (λ c → Rat._·_ (fiberMass k (empty-base k) empty-fibers (empty-finite k) c)
    (componentWeightN {n = k} (empty-base k) c))

empty-total-mass-zero : (k : ℕ)
  → hcardN (suc k) (empty-total-finite k) ≡ qzero
empty-total-mass-zero k = snd (empty-theorem k) ∙ empty-rhs-zero k

empty-total-mass-zero-for : (k : ℕ) (f : PF (suc k) EmptyTotal)
  → hcardN (suc k) f ≡ qzero
empty-total-mass-zero-for k f = general-dependent-sum-formula k
  (empty-base k) empty-fibers (empty-finite k) f ∙ empty-rhs-zero k

-- Closed higher-index specializations, still obtained from the actual T3
-- general theorem.  No geometric K(C₂,3) witness is asserted here.
heterogeneous-T3-mass-three : hcardN 3 (heterogeneous-total-finite 2) ≡ natℚ 3
heterogeneous-T3-mass-three = heterogeneous-total-mass-three 2

empty-T3-mass-zero : hcardN 3 (empty-total-finite 2) ≡ qzero
empty-T3-mass-zero = empty-total-mass-zero 2
