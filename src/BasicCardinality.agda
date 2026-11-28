{-# OPTIONS --cubical --safe #-}
module BasicCardinality where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_; +IdR)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid
open import GroupoidCardinality
open import ActionWeights using (reciprocal-cong)
open import FiniteEvaluation
import FiniteSums as FS

one : ℚ
one = [ pos 1 / (1+ 0) ]
zeroQ : ℚ
zeroQ = [ pos 0 / (1+ 0) ]

hcard-empty : {ℓ : Level} {X : Type ℓ} (fin : PiFiniteGroupoid X)
  → (X → ⊥) → hcard fin ≡ zeroQ
hcard-empty fin notX = finiteSum-empty ℚAdd
  (PiFiniteGroupoid.finite-components fin)
  (ST.rec (isProp→isSet isProp⊥) notX) (component-weight fin)

module _ {ℓ : Level} {X : Type ℓ} (fin : PiFiniteGroupoid X) (c : isContr X) where
  components-contractible : isContr ST.∥ X ∥₂
  components-contractible = ST.∣ fst c ∣₂ ,
    ST.elim (λ y → isProp→isSet (ST.squash₂ _ _))
      (λ y → cong ST.∣_∣₂ (snd c y))
  contractible-loop-count : (x : X) → loop-size fin x ≡ 1
  contractible-loop-count x = isContr→card≡1 (_ , PiFiniteGroupoid.finite-loops fin x)
    (isContr→isContrPath c x x)
  contractible-point-weight : (x : X) → point-weight fin x ≡ one
  contractible-point-weight x = reciprocal-cong (loop-size-positive fin x)
    (suc-≤-suc zero-≤) (contractible-loop-count x)
  contractible-component-weight : (x : ST.∥ X ∥₂) → component-weight fin x ≡ one
  contractible-component-weight = ST.elim (λ x → isProp→isSet (isSetℚ _ _))
    contractible-point-weight
  hcard-contractible : hcard fin ≡ one
  hcard-contractible = finiteSum-ext ℚAdd (PiFiniteGroupoid.finite-components fin)
    (component-weight fin) (λ _ → one) contractible-component-weight
    ∙ finiteSum-const ℚAdd (PiFiniteGroupoid.finite-components fin) one
    ∙ cong (λ n → FS.repeat ℚAdd n one)
      (isContr→card≡1 (_ , PiFiniteGroupoid.finite-components fin) components-contractible)
    ∙ +IdR one
