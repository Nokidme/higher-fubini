{-# OPTIONS --cubical --safe #-}
module GenericFinite where

-- Recursive intrinsic finiteness.  The successor stores an ambient h-level
-- as requested by the public contract; PF-level exports the actual level.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using
  (_≃_; equivToIso; invEq; invEquiv; secEq; compEquiv)
open import Cubical.Foundations.Equiv.Properties using
  (congEquiv; conjugatePathEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST

private
  variable
    ℓ ℓ' : Level
    X : Type ℓ
    Y : Type ℓ'

PF : (n : ℕ) (X : Type ℓ) → Type ℓ
PF zero X = isFinSet X
PF (suc n) X = isOfHLevel (suc (suc (suc n))) X ×
  (isFinSet ST.∥ X ∥₂ × ((x : X) → PF n (x ≡ x)))

PF-isProp : (n : ℕ) → isProp (PF n X)
PF-isProp zero = isPropIsFinSet
PF-isProp (suc n) = isProp× (isPropIsOfHLevel (suc (suc (suc n))))
  (isProp× isPropIsFinSet (isPropΠ λ _ → PF-isProp n))

PF-level : {n : ℕ} → PF n X → isOfHLevel (suc (suc n)) X
PF-level {n = zero} = isFinSet→isSet
PF-level {n = suc n} finite = finite .fst

PF-components : {n : ℕ} → PF n X → isFinSet ST.∥ X ∥₂
PF-components {n = zero} finite = EquivPresIsFinSet
  (invEquiv (ST.setTruncIdempotent≃ (isFinSet→isSet finite))) finite
PF-components {n = suc n} finite = finite .snd .fst

PF-loop : {n : ℕ} → PF (suc n) X → (x : X) → PF n (x ≡ x)
PF-loop finite = finite .snd .snd

-- This transfer works between different universes.  No univalence transport
-- of PF is needed: components and loops are moved by their actual equivalences.
PF-equiv : {n : ℕ} → X ≃ Y → PF n X → PF n Y
PF-equiv {n = zero} e = EquivPresIsFinSet e
PF-equiv {n = suc n} e finite =
  isOfHLevelRespectEquiv (suc (suc (suc n))) e (finite .fst) ,
  (EquivPresIsFinSet (isoToEquiv (ST.setTruncIso (equivToIso e)))
    (finite .snd .fst) ,
   λ y → PF-equiv {n = n}
     (compEquiv (congEquiv e) (conjugatePathEquiv (secEq e y)))
     (PF-loop finite (invEq e y)))

open import Cubical.Data.Empty using (⊥*; isProp⊥*; uninhabEquiv)
open import Cubical.Data.FinSet.Properties using
  (isDecProp→isFinSet; isFinSet→Discrete)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.HITs.PropositionalTruncation as PT

PF-empty : (n : ℕ) → PF n (⊥* {ℓ = ℓ})
PF-empty zero = isDecProp→isFinSet isProp⊥* (no λ ())
PF-empty (suc n) = isProp→isOfHLevelSuc (suc (suc n)) isProp⊥* ,
  (PF-components {n = zero} (PF-empty zero) , λ ())

PF-uninhabited : (n : ℕ) → (X → ⊥* {ℓ = ℓ-zero}) → PF n X
PF-uninhabited n absent = PF-equiv {n = n}
  (uninhabEquiv {A = ⊥* {ℓ = ℓ-zero}} (λ ()) (λ x → absent x .lower))
  (PF-empty n)

-- Decide component equality in the actual finite set of components.  A
-- positive answer supplies only a mere connecting path; its elimination is
-- into the proposition PF n (x ≡ y), never into a chosen connecting path.
PF-hom : {n : ℕ} → PF (suc n) X → (x y : X) → PF n (x ≡ y)
PF-hom {n = n} finite x y with
  isFinSet→Discrete (PF-components {n = suc n} finite) ST.∣ x ∣₂ ST.∣ y ∣₂
... | yes same = PT.rec (PF-isProp n)
  (λ p → PF-equiv {n = n} (compPathrEquiv p) (PF-loop finite x))
  (Iso.fun ST.PathIdTrunc₀Iso same)
... | no different = PF-uninhabited n
  (λ p → lift (different (cong ST.∣_∣₂ p)))

open import Cubical.Data.FinSet.Constructors using (isFinSet≡)
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet)

PF-raise : {n : ℕ} → PF n X → PF (suc n) X
PF-raise {n = zero} finite = isOfHLevelSuc 2 (isFinSet→isSet finite) ,
  (PF-components {n = zero} finite , λ x → isFinSet≡ (_ , finite) x x)
PF-raise {n = suc n} finite =
  isOfHLevelSuc (suc (suc (suc n))) (PF-level {n = suc n} finite) ,
  (PF-components {n = suc n} finite ,
   λ x → PF-raise {n = n} (PF-loop finite x))

PF-finite-set : (n : ℕ) → isFinSet X → PF n X
PF-finite-set zero finite = finite
PF-finite-set (suc n) finite = PF-raise {n = n} (PF-finite-set n finite)

PF-contractible : (n : ℕ) → isContr X → PF n X
PF-contractible n contractible = PF-finite-set n (isContr→isFinSet contractible)
