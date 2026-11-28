{-# OPTIONS --cubical --safe #-}
module ContractibleFibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd)
import Cubical.Data.Rationals.Properties as Rat
open import GroupoidCardinality using (hcard)
open import BasicCardinality using (hcard-contractible)
open import TwoFinite
open import TwoCardinality
open import PathFibration using (contractible-groupoid-finite)

finite2-along-equivalence : {ℓ : Level} {X Y : Type ℓ}
  → X ≃ Y → PiFinite2 Y → PiFinite2 X
finite2-along-equivalence e fin = subst PiFinite2 (sym (ua e)) fin

module _ {ℓ : Level} {B : Type ℓ} (fin : PiFinite2 B)
  (P : B → Type ℓ) (contractible-fibers : (b : B) → isContr (P b)) where

  contractible-family-finite : PiFinite2 (Σ B P)
  contractible-family-finite = finite2-along-equivalence
    (Σ-contractSnd contractible-fibers) fin

  -- No connectedness assumption is needed for this special case.
  contractible-family-formula : (b : B)
    → hcard2 contractible-family-finite
      ≡ Rat._·_ (hcard (contractible-groupoid-finite (contractible-fibers b)))
          (hcard2 fin)
  contractible-family-formula b = hcard2-equivalence-invariant
      (Σ-contractSnd contractible-fibers) contractible-family-finite fin
    ∙ sym (cong (λ q → Rat._·_ q (hcard2 fin))
        (hcard-contractible (contractible-groupoid-finite (contractible-fibers b))
          (contractible-fibers b))
      ∙ Rat.·IdL (hcard2 fin))
