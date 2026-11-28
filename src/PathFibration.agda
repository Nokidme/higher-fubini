{-# OPTIONS --cubical --safe #-}
module PathFibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; ΣPathP)
open import Cubical.Data.Nat.Order using (_>_; isProp≤; suc-≤-suc; zero-≤)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Rationals.Properties as Rat
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard)
import RationalCounting as RC
open import TwoFinite
open import TwoCardinality
open import LoopCardinality using (loop-hcard-ratio; reciprocal-cong)
open import RationalReciprocal using (one; reciprocal-ratios)

components-of-contractible : {ℓ : Level} {X : Type ℓ}
  → isContr X → isContr ST.∥ X ∥₂
components-of-contractible c = ST.∣ fst c ∣₂ ,
  ST.elim (λ y → isProp→isSet (ST.squash₂ _ _))
    (λ y → cong ST.∣_∣₂ (snd c y))

contractible-groupoid-finite : {ℓ : Level} {X : Type ℓ}
  → isContr X → PiFiniteGroupoid X
PiFiniteGroupoid.groupoid (contractible-groupoid-finite c) =
  isSet→isGroupoid (isProp→isSet (isContr→isProp c))
PiFiniteGroupoid.finite-components (contractible-groupoid-finite c) =
  isContr→isFinSet (components-of-contractible c)
PiFiniteGroupoid.finite-loops (contractible-groupoid-finite c) x =
  isContr→isFinSet (isContr→isContrPath c x x)

contractible-two-finite : {ℓ : Level} {X : Type ℓ}
  → isContr X → PiFinite2 X
PiFinite2.two-type (contractible-two-finite c) =
  isGroupoid→is2Groupoid (isSet→isGroupoid (isProp→isSet (isContr→isProp c)))
PiFinite2.finite-components (contractible-two-finite c) =
  isContr→isFinSet (components-of-contractible c)
PiFinite2.finite-loop-groupoids (contractible-two-finite c) x =
  contractible-groupoid-finite (isContr→isContrPath c x x)

-- This result applies to any finite2 proof data on a contractible type.
hcard2-contractible : {ℓ : Level} {X : Type ℓ}
  (fin : PiFinite2 X) (c : isContr X) → hcard2 fin ≡ one
hcard2-contractible fin c = hcard2-connected fin x
    (components-of-contractible c)
  ∙ cong (λ m → RC.r m (loop-component-count fin x)
      (loop-component-count-positive fin x)) count2
  ∙ reciprocal-cong (loop-component-count-positive fin x)
      (suc-≤-suc zero-≤) count1
  where
  x = fst c
  loop-fin = PiFinite2.finite-loop-groupoids fin x
  loops-contr = isContr→isContrPath c x x
  count1 : loop-component-count fin x ≡ 1
  count1 = isContr→card≡1
    (_ , PiFiniteGroupoid.finite-components loop-fin)
    (components-of-contractible loops-contr)
  count2 : identity-2-loop-count fin x ≡ 1
  count2 = isContr→card≡1
    (_ , PiFiniteGroupoid.finite-loops loop-fin refl)
    (isContr→isContrPath loops-contr refl refl)

-- The total space is the genuine dependent sum of the path family.
PathTotal : {ℓ : Level} {B : Type ℓ} → B → Type ℓ
PathTotal {B = B} b = Σ[ y ∈ B ] (b ≡ y)

path-total-finite : {ℓ : Level} {B : Type ℓ} (b : B)
  → PiFinite2 (PathTotal b)
path-total-finite b = contractible-two-finite (isContrSingl b)

module _ {ℓ : Level} {B : Type ℓ} (fin : PiFinite2 B) (b : B)
  (connected : isContr ST.∥ B ∥₂) where
  private
    loop-fin = PiFinite2.finite-loop-groupoids fin b

  loop-base-product : Rat._·_ (hcard loop-fin) (hcard2 fin) ≡ one
  loop-base-product = cong₂ Rat._·_
      (loop-hcard-ratio b loop-fin) (hcard2-connected fin b connected)
    ∙ reciprocal-ratios (loop-component-count fin b)
        (identity-2-loop-count fin b)
        (loop-component-count-positive fin b)
        (identity-2-loop-count-positive fin b)

  -- A nontrivial higher-base fibration case, not the arbitrary-family theorem.
  path-fibration-formula : hcard2 (path-total-finite b)
    ≡ Rat._·_ (hcard loop-fin) (hcard2 fin)
  path-fibration-formula = hcard2-contractible (path-total-finite b)
      (isContrSingl b) ∙ sym loop-base-product
