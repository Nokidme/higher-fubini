{-# OPTIONS --cubical --safe #-}
module FiniteDescent where

-- Imported foundations: FinSet cardEquiv and coherent SetQuotient recursors.
-- No enumeration is selected from propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.HITs.SetQuotients as SetQuotient
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties public using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Data.Rationals using (ℚ; isSetℚ)

private
  variable
    ℓ ℓ' : Level

finite : {A : Type ℓ} → isFinSet A → FinSet ℓ
finite {A = A} aFin = A , aFin

cardOf : {A : Type ℓ} → isFinSet A → ℕ
cardOf aFin = card (finite aFin)

cardOf-coherent : {A : Type ℓ} (aFin bFin : isFinSet A) → cardOf aFin ≡ cardOf bFin
cardOf-coherent aFin bFin = cong fst (isPropIsFinSet aFin bFin)

cardOf-equiv : {A : Type ℓ} {B : Type ℓ'}
  → (e : A ≃ B) (aFin : isFinSet A) (bFin : isFinSet B)
  → cardOf aFin ≡ cardOf bFin
cardOf-equiv e aFin bFin = cardEquiv (finite aFin) (finite bFin) ∣ e ∣₁

-- Relation invariance is essential; isSet ℚ alone is not enough to
-- eliminate a mere enumeration into a numerical value.
quotient-rational : {A : Type₀} {R : A → A → Type₀}
  → (f : A → ℚ) → ((a b : A) → R a b → f a ≡ f b) → A / R → ℚ
quotient-rational f respects = SetQuotient.rec isSetℚ f respects

quotient-rational-β : {A : Type₀} {R : A → A → Type₀}
  → (f : A → ℚ) → (respects : (a b : A) → R a b → f a ≡ f b)
  → (a : A) → quotient-rational f respects [ a ] ≡ f a
quotient-rational-β f respects a = refl

quotient-rational-unique : {A : Type₀} {R : A → A → Type₀}
  → (f : A → ℚ) → (respects : (a b : A) → R a b → f a ≡ f b)
  → (q : A / R → ℚ) → ((a : A) → q [ a ] ≡ f a)
  → quotient-rational f respects ≡ q
quotient-rational-unique f respects q agrees =
  funExt λ x → SetQuotient.elimProp
    (λ z → isSetℚ (quotient-rational f respects z) (q z))
    (λ a → sym (agrees a)) x

-- Remaining: coherent weighted sums and invariant groupoid cardinality.
