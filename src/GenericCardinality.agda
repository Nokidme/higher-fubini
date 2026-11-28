{-# OPTIONS --cubical --safe #-}
module GenericCardinality where

-- The recursion uses only recursive pi-finiteness, finite summation, and the
-- certified reciprocal constructed from positivity.  No cardinality law is
-- stored in PF or supplied as an assumption.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; equivToIso)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using
  (isInhab→card>0; isEmpty→card≡0; cardEquiv)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericRational
open import GenericPositiveSum
open import OpaqueRationalSums

private
  variable
    ℓ : Level
    X : Type ℓ

mutual
  hcardN : (n : ℕ) → PF n X → ℚ
  hcardN zero f = natℚ (fst f)
  hcardN (suc n) f = qsum (_ , PF-components {n = suc n} f)
    (componentWeightN {n = n} f)

  hcardN-positive : (n : ℕ) (f : PF n X) → PT.∥ X ∥₁
    → Positive (hcardN n f)
  hcardN-positive zero f inhabited =
    natℚ-positive (fst f) (isInhab→card>0 (_ , f) inhabited)
  hcardN-positive (suc n) f inhabited = qsum-positive
    (_ , PF-components {n = suc n} f) (componentWeightN {n = n} f)
    (componentWeightN-positive {n = n} f) (PT.map ST.∣_∣₂ inhabited)

  pointWeightN : {n : ℕ} → PF (suc n) X → X → ℚ
  pointWeightN {n = n} f x = reciprocal (hcardN n (PF-loop {n = n} f x))
    (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)

  pointWeightN-positive : {n : ℕ} (f : PF (suc n) X) (x : X)
    → Positive (pointWeightN {n = n} f x)
  pointWeightN-positive {n = n} f x =
    reciprocal-positive (hcardN n (PF-loop {n = n} f x))
      (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)

  componentWeightN : {n : ℕ} → PF (suc n) X → ST.∥ X ∥₂ → ℚ
  componentWeightN {n = n} f = ST.rec isSetℚ (pointWeightN {n = n} f)

  componentWeightN-positive : {n : ℕ} (f : PF (suc n) X)
    (c : ST.∥ X ∥₂) → Positive (componentWeightN {n = n} f c)
  componentWeightN-positive {n = n} f =
    ST.elim (λ _ → isProp→isSet PT.isPropPropTrunc)
      (pointWeightN-positive {n = n} f)

componentWeightN-β : {n : ℕ} (f : PF (suc n) X) (x : X)
  → componentWeightN {n = n} f ST.∣ x ∣₂ ≡ pointWeightN {n = n} f x
componentWeightN-β f x = refl

pointWeightN-unit : {n : ℕ} (f : PF (suc n) X) (x : X)
  → Rat._·_ (hcardN n (PF-loop {n = n} f x)) (pointWeightN {n = n} f x) ≡ qone
pointWeightN-unit {n = n} f x =
  reciprocal-law (hcardN n (PF-loop {n = n} f x))
    (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)

hcardN-nonnegative : (n : ℕ) (f : PF n X) → NonNegative (hcardN n f)
hcardN-nonnegative zero f = natℚ-nonnegative (fst f)
hcardN-nonnegative (suc n) f =
  qsum-nonnegative (_ , PF-components {n = suc n} f)
    (componentWeightN {n = n} f)
    (λ c → positive→nonnegative (componentWeightN-positive {n = n} f c))

hcardN-independent : {n : ℕ} (f g : PF n X) → hcardN n f ≡ hcardN n g
hcardN-independent {n = n} f g = cong (hcardN n) (PF-isProp n f g)

-- Equivalence invariance is proved recursively using actual loop and
-- component equivalences.  Source and target universes may differ.
mutual
  hcardN-equiv : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} {n : ℕ}
    → X ≃ Y → (f : PF n X) (g : PF n Y)
    → hcardN n f ≡ hcardN n g
  hcardN-equiv {n = zero} e f g = cong natℚ (cardEquiv (_ , f) (_ , g) PT.∣ e ∣₁)
  hcardN-equiv {n = suc n} e f g =
    qsum-ext (_ , PF-components {n = suc n} f)
      (componentWeightN {n = n} f)
      (λ c → componentWeightN {n = n} g (ST.map (fst e) c))
      (componentWeightN-equiv {n = n} e f g)
    ∙ qsum-equiv (_ , PF-components {n = suc n} f)
      (_ , PF-components {n = suc n} g)
      (isoToEquiv (ST.setTruncIso (equivToIso e))) (componentWeightN {n = n} g)

  pointWeightN-equiv : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} {n : ℕ}
    → (e : X ≃ Y) (f : PF (suc n) X) (g : PF (suc n) Y) (x : X)
    → pointWeightN {n = n} f x ≡ pointWeightN {n = n} g (fst e x)
  pointWeightN-equiv {n = n} e f g x = reciprocal-cong
    (hcardN-positive n (PF-loop {n = n} f x) PT.∣ refl ∣₁)
    (hcardN-positive n (PF-loop {n = n} g (fst e x)) PT.∣ refl ∣₁)
    (hcardN-equiv {n = n} (congEquiv e)
      (PF-loop {n = n} f x) (PF-loop {n = n} g (fst e x)))

  componentWeightN-equiv : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'} {n : ℕ}
    → (e : X ≃ Y) (f : PF (suc n) X) (g : PF (suc n) Y) (c : ST.∥ X ∥₂)
    → componentWeightN {n = n} f c
      ≡ componentWeightN {n = n} g (ST.map (fst e) c)
  componentWeightN-equiv {n = n} e f g =
    ST.elim (λ _ → isProp→isSet (isSetℚ _ _)) (pointWeightN-equiv {n = n} e f g)

hcardN-uninhabited : {n : ℕ} (f : PF n X) → (X → Empty.⊥)
  → hcardN n f ≡ qzero
hcardN-uninhabited {n = zero} f absent = cong natℚ (isEmpty→card≡0 (_ , f) absent)
hcardN-uninhabited {n = suc n} f absent =
  qsum-empty (_ , PF-components {n = suc n} f)
    (ST.rec (isProp→isSet Empty.isProp⊥) absent) (componentWeightN {n = n} f)

hcardN-empty : {ℓ : Level} (n : ℕ)
  → hcardN n (PF-empty {ℓ = ℓ} n) ≡ qzero
hcardN-empty n = hcardN-uninhabited {n = n} (PF-empty n) (λ ())

pointWeightN-independent : {n : ℕ} (f g : PF (suc n) X) (x : X)
  → pointWeightN {n = n} f x ≡ pointWeightN {n = n} g x
pointWeightN-independent {n = n} f g x =
  cong (λ z → pointWeightN {n = n} z x) (PF-isProp (suc n) f g)

hcardN-connected : {n : ℕ} (f : PF (suc n) X) (x : X)
  → isContr ST.∥ X ∥₂ → hcardN (suc n) f ≡ pointWeightN {n = n} f x
hcardN-connected {n = n} f x connected =
  qsum-singleton (_ , PF-components {n = suc n} f) connected
    (componentWeightN {n = n} f)
  ∙ cong (componentWeightN {n = n} f) (snd connected ST.∣ x ∣₂)
  ∙ componentWeightN-β {n = n} f x
