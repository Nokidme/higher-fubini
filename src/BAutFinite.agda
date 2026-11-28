{-# OPTIONS --cubical --safe #-}
module BAutFinite where

-- UNCHECKED DRAFT: main's serial AgdaLab acceptance is required.
-- Source APIs inspected against Cubical d69d74c8da03c70325718f96d578d51b622e1dbf.
-- All witnesses are geometric; no cardinality or mass assumption is supplied.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; LiftEquiv)
open import Cubical.Foundations.Univalence using (univalence)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_>_; suc-≤-suc; zero-≤)
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Data.Fin.LehmerCode using (factorial)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isFinSet→isSet; card; FinSet≡; isGroupoidFinSet)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSetFin; isContr→isFinSet)
open import Cubical.Data.FinSet.Constructors using
  (isFinSetAut; isFinSetTypeAut)
open import Cubical.Data.FinSet.Cardinality using (cardAut; isContr→card≡1)
open import Cubical.Data.FinType.FiniteStructure using
  (FinSetOfCard; FinSetOfCard≡; isPathConnectedFinSetOfCard)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using
  (PiFiniteGroupoid; loop-size; loop-size-positive; point-weight; component-weight)
open import GroupoidCardinality using (hcard; ℚAdd; hcard-structure-independent)
open import FiniteDescent using (cardOf-equiv)
open import FiniteEvaluation using (finiteSum-ext; finiteSum-const)
open import ActionWeights using (reciprocal-cong)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using (hcard2; hcard2-connected)
import LowerCompatibility as LC
import RationalCounting as RC
import FiniteSums as FS

one-positive : 1 > 0
one-positive = suc-≤-suc zero-≤

-- A source adapter for ANY finite set, rather than a supplied numerical mass.
finite-set-groupoid : {ℓ : Level} {A : Type ℓ}
  → isFinSet A → PiFiniteGroupoid A
PiFiniteGroupoid.groupoid (finite-set-groupoid f) =
  isSet→isGroupoid (isFinSet→isSet f)
PiFiniteGroupoid.finite-components (finite-set-groupoid f) =
  EquivPresIsFinSet (invEquiv (ST.setTruncIdempotent≃ (isFinSet→isSet f))) f
PiFiniteGroupoid.finite-loops (finite-set-groupoid f) x =
  isContr→isFinSet (refl , isFinSet→isSet f x x refl)

module _ {ℓ : Level} {A : Type ℓ} (f : isFinSet A) where
  private
    sf : PiFiniteGroupoid A
    sf = finite-set-groupoid f

  finite-set-loop-count : (x : A) → loop-size sf x ≡ 1
  finite-set-loop-count x = isContr→card≡1
    (_ , PiFiniteGroupoid.finite-loops sf x)
    (refl , isFinSet→isSet f x x refl)

  finite-set-component-count : fst (PiFiniteGroupoid.finite-components sf) ≡ fst f
  finite-set-component-count = cardOf-equiv
    (ST.setTruncIdempotent≃ (isFinSet→isSet f))
    (PiFiniteGroupoid.finite-components sf) f

  private
    set-point-weight : (x : A) → point-weight sf x ≡ RC.r 1 1 one-positive
    set-point-weight x = reciprocal-cong (loop-size-positive sf x)
      one-positive (finite-set-loop-count x)

    set-component-weight : (c : ST.∥ A ∥₂)
      → component-weight sf c ≡ RC.r 1 1 one-positive
    set-component-weight = ST.elim
      (λ _ → isProp→isSet (isSetℚ _ _)) set-point-weight

  abstract
    finite-set-cardinality : hcard sf ≡ RC.r (fst f) 1 one-positive
    finite-set-cardinality = finiteSum-ext ℚAdd
        (PiFiniteGroupoid.finite-components sf)
        (component-weight sf) (λ _ → RC.r 1 1 one-positive)
        set-component-weight
      ∙ finiteSum-const ℚAdd (PiFiniteGroupoid.finite-components sf)
          (RC.r 1 1 one-positive)
      ∙ cong (λ k → FS.repeat ℚAdd k (RC.r 1 1 one-positive))
          finite-set-component-count
      ∙ RC.repeat-reciprocal (fst f) 1 one-positive

    -- The finite groupoid witness may have been independently constructed.
    finite-set-cardinality-for : (g : PiFiniteGroupoid A)
      → hcard g ≡ RC.r (fst f) 1 one-positive
    finite-set-cardinality-for g = hcard-structure-independent g sf
      ∙ finite-set-cardinality

-- The actual lift needed to apply the SAME-LEVEL connected fibration theorem.
Lift₁ : Type₀ → Type₁
Lift₁ A = Lift {ℓ-zero} {ℓ-suc ℓ-zero} A

lifted-source-finite : {A : Type₀} → isFinSet A → isFinSet (Lift₁ A)
lifted-source-finite f = EquivPresIsFinSet LiftEquiv f

-- This works for ANY target witness, not only EquivPresIsFinSet's output.
lifted-source-witness-card : {A : Type₀} (f : isFinSet A)
  (g : isFinSet (Lift₁ A)) → fst g ≡ fst f
lifted-source-witness-card f g = cardOf-equiv (invEquiv LiftEquiv) g f

lifted-source-groupoid : {A : Type₀}
  → isFinSet A → PiFiniteGroupoid (Lift₁ A)
lifted-source-groupoid f = finite-set-groupoid (lifted-source-finite f)

abstract
  lifted-source-cardinality-for : {A : Type₀} (f : isFinSet A)
    (g : PiFiniteGroupoid (Lift₁ A)) → hcard g ≡ RC.r (fst f) 1 one-positive
  lifted-source-cardinality-for f g =
    finite-set-cardinality-for (lifted-source-finite f) g
    ∙ cong (λ k → RC.r k 1 one-positive)
        (lifted-source-witness-card f (lifted-source-finite f))

-- BAut(Fin n) is the library fixed-cardinality component, literally Type₁.
BAut : ℕ → Type₁
BAut n = FinSetOfCard ℓ-zero n

carrier : {n : ℕ} → BAut n → Type₀
carrier X = fst (fst X)

carrier-finite : {n : ℕ} (X : BAut n) → isFinSet (carrier X)
carrier-finite X = snd (fst X)

carrier-card : {n : ℕ} (X : BAut n) → fst (carrier-finite X) ≡ n
carrier-card X = snd X

basepoint : (n : ℕ) → BAut n
basepoint n = (Fin n , isFinSetFin) , refl

BAut-connected : (n : ℕ) → isContr ST.∥ BAut n ∥₂
BAut-connected n = isPathConnectedFinSetOfCard

-- Both propositional structures are removed by ACTUAL path equivalences.
BAut-path-equiv : {n : ℕ} (X Y : BAut n)
  → (carrier X ≡ carrier Y) ≃ (X ≡ Y)
BAut-path-equiv X Y = compEquiv (FinSet≡ (fst X) (fst Y))
  (FinSetOfCard≡ X Y)

BAut-finite-loops : {n : ℕ} (X : BAut n) → isFinSet (X ≡ X)
BAut-finite-loops X = EquivPresIsFinSet (BAut-path-equiv X X)
  (isFinSetTypeAut (fst X))

-- Arbitrary loop-finiteness witnesses have the automorphism cardinal n!.
-- No normalization of the transferred witness is asserted by refl.
BAut-loop-count : {n : ℕ} (X : BAut n) (f : isFinSet (X ≡ X))
  → fst f ≡ factorial n
BAut-loop-count X f =
  cardOf-equiv (invEquiv (BAut-path-equiv X X)) f (isFinSetTypeAut (fst X))
  ∙ cardOf-equiv univalence (isFinSetTypeAut (fst X)) (isFinSetAut (fst X))
  ∙ cardAut (fst X)
  ∙ cong factorial (carrier-card X)

BAut-finite-groupoid : (n : ℕ) → PiFiniteGroupoid (BAut n)
PiFiniteGroupoid.groupoid (BAut-finite-groupoid n) =
  isGroupoidΣ isGroupoidFinSet
    (λ X → isSet→isGroupoid (isProp→isSet (isSetℕ (card X) n)))
PiFiniteGroupoid.finite-components (BAut-finite-groupoid n) =
  isContr→isFinSet (BAut-connected n)
PiFiniteGroupoid.finite-loops (BAut-finite-groupoid n) = BAut-finite-loops

BAut-finite2 : (n : ℕ) → PiFinite2 (BAut n)
BAut-finite2 n = LC.groupoid-as-two-finite (BAut-finite-groupoid n)

factorial-positive : (n : ℕ) → factorial n > 0
factorial-positive n = subst (λ k → k > 0)
  (BAut-loop-count (basepoint n) (BAut-finite-loops (basepoint n)))
  (loop-size-positive (BAut-finite-groupoid n) (basepoint n))

abstract
  BAut-base-cardinality : {n : ℕ} (X : BAut n)
    → hcard2 (BAut-finite2 n) ≡ RC.r 1 (factorial n) (factorial-positive n)
  BAut-base-cardinality {n = n} X =
    hcard2-connected (BAut-finite2 n) X (BAut-connected n)
    ∙ LC.groupoid-point-weight (BAut-finite-groupoid n) X
    ∙ reciprocal-cong (loop-size-positive (BAut-finite-groupoid n) X)
        (factorial-positive n) (BAut-loop-count X (BAut-finite-loops X))

-- Underlying finite set, lifted once; not the universe of pointed sets.
tautological : {n : ℕ} → BAut n → Type₁
tautological X = Lift₁ (carrier X)

tautological-finite-set : {n : ℕ} (X : BAut n) → isFinSet (tautological X)
tautological-finite-set X = lifted-source-finite (carrier-finite X)

tautological-finite : {n : ℕ} (X : BAut n)
  → PiFiniteGroupoid (tautological X)
tautological-finite X = lifted-source-groupoid (carrier-finite X)

tautological-witness-card : {n : ℕ} (X : BAut n)
  (g : isFinSet (tautological X)) → fst g ≡ n
tautological-witness-card X g = lifted-source-witness-card (carrier-finite X) g
  ∙ carrier-card X

abstract
  tautological-cardinality-for : {n : ℕ} (X : BAut n)
    (g : PiFiniteGroupoid (tautological X)) → hcard g ≡ RC.r n 1 one-positive
  tautological-cardinality-for X g =
    lifted-source-cardinality-for (carrier-finite X) g
    ∙ cong (λ k → RC.r k 1 one-positive) (carrier-card X)

  tautological-cardinality : {n : ℕ} (X : BAut n)
    → hcard (tautological-finite X) ≡ RC.r n 1 one-positive
  tautological-cardinality X = tautological-cardinality-for X
    (tautological-finite X)
