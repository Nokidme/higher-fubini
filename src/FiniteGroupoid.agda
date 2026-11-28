{-# OPTIONS --cubical --safe #-}
module FiniteGroupoid where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_>_; <→≢)
open import Cubical.Data.NatPlusOne.Base using (ℕ₊₁; 1+_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import Cubical.HITs.SetTruncation as ST

record PiFiniteGroupoid {ℓ : Level} (X : Type ℓ) : Type ℓ where
  field
    groupoid : isGroupoid X
    finite-components : isFinSet ST.∥ X ∥₂
    finite-loops : (x : X) → isFinSet (x ≡ x)

positive-denominator : (n : ℕ) → n > 0 → ℕ₊₁
positive-denominator zero p = Empty.rec (<→≢ p refl)
positive-denominator (suc n) p = 1+ n

module _ {ℓ : Level} {X : Type ℓ} (fin : PiFiniteGroupoid X) where
  open PiFiniteGroupoid fin
  loop-size : X → ℕ
  loop-size x = fst (finite-loops x)
  loop-size-positive : (x : X) → loop-size x > 0
  loop-size-positive x = isInhab→card>0 (_ , finite-loops x) ∣ refl ∣₁
  point-weight : X → ℚ
  point-weight x = [ pos 1 / positive-denominator (loop-size x) (loop-size-positive x) ]
  component-weight : ST.∥ X ∥₂ → ℚ
  component-weight = ST.rec isSetℚ point-weight
  component-weight-β : (x : X) → component-weight ST.∣ x ∣₂ ≡ point-weight x
  component-weight-β x = refl
-- Scalar hcard and the group-action mass formula are not asserted here.
