{-# OPTIONS --cubical --safe #-}
module OpaqueRationalSums where

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.Rationals.Properties using (_+_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
import Cubical.Data.FinSet.Induction as Ind
open import GroupoidCardinality using (sumFinite; ℚAdd)
open import FiniteEvaluation using (finiteSum-empty; finiteSum-singleton; finiteSum-ext)
open import RationalCoproduct using (rational-sum-coproduct)

-- This is an elaboration boundary, not a replacement invariant. Agreement
-- with the already-defined enumeration-independent sum is explicitly proved.
abstract
  qsum : {ℓ : Level} (X : FinSet ℓ) → (fst X → ℚ) → ℚ
  qsum X f = sumFinite (snd X) f

  qsum-β : {ℓ : Level} (X : FinSet ℓ) (f : fst X → ℚ)
    → qsum X f ≡ sumFinite (snd X) f
  qsum-β X f = refl

  qsum-empty : {ℓ : Level} (X : FinSet ℓ)
    → (fst X → ⊥) → (f : fst X → ℚ) → qsum X f ≡ [ pos 0 / (1+ 0) ]
  qsum-empty X notX f = finiteSum-empty ℚAdd (snd X) notX f

  qsum-singleton : {ℓ : Level} (X : FinSet ℓ)
    → (c : isContr (fst X)) (f : fst X → ℚ) → qsum X f ≡ f (fst c)
  qsum-singleton X c f = finiteSum-singleton ℚAdd (snd X) c f

  qsum-coproduct : {ℓ : Level} (X Y : FinSet ℓ)
    (f : fst X ⊎ fst Y → ℚ)
    → qsum (Ind._+_ X Y) f
      ≡ qsum X (λ x → f (inl x)) + qsum Y (λ y → f (inr y))
  qsum-coproduct X Y f = rational-sum-coproduct (snd X) (snd Y) f

  qsum-ext : {ℓ : Level} (X : FinSet ℓ) (f g : fst X → ℚ)
    → ((x : fst X) → f x ≡ g x) → qsum X f ≡ qsum X g
  qsum-ext X f g h = finiteSum-ext ℚAdd (snd X) f g h
