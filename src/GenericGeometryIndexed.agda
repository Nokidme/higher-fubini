{-# OPTIONS --cubical --safe #-}
module GenericGeometryIndexed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using
  (Iso; isoToEquiv; compIso; invIso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (Σ-contractFstIso; ΣPathIsoPathΣ)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
import Cubical.HITs.SetTruncation as ST
open import GenericFinite

-- The base and fibers may live in different universes.
module _ {ℓ ℓ' : Level} {A : Type ℓ} (A-set : isSet A)
  (X : A → Type ℓ') where

  indexed-components-iso :
    Iso ST.∥ Σ A X ∥₂ (Σ[ a ∈ A ] ST.∥ X a ∥₂)
  indexed-components-iso = compIso ST.IsoSetTruncateSndΣ
    (ST.setTruncIdempotentIso (isSetΣ A-set λ _ → ST.squash₂))

  indexed-components-equiv :
    ST.∥ Σ A X ∥₂ ≃ (Σ[ a ∈ A ] ST.∥ X a ∥₂)
  indexed-components-equiv = isoToEquiv indexed-components-iso

  indexed-components-β : (a : A) (x : X a)
    → indexed-components-equiv .fst ST.∣ a , x ∣₂ ≡ (a , ST.∣ x ∣₂)
  indexed-components-β a x = refl

  indexed-fiber-path-iso : (a : A) (x y : X a)
    → Iso (x ≡ y) (Path (Σ A X) (a , x) (a , y))
  indexed-fiber-path-iso a x y = compIso
    (invIso (Σ-contractFstIso
      {A = a ≡ a} {B = λ p → PathP (λ i → X (p i)) x y}
      (refl , A-set a a refl)))
    (ΣPathIsoPathΣ {A = λ i → A} {B = λ i a → X a}
      {x = a , x} {y = a , y})

  indexed-loop-equiv : (a : A) (x : X a)
    → (x ≡ x) ≃ Path (Σ A X) (a , x) (a , x)
  indexed-loop-equiv a x = isoToEquiv (indexed-fiber-path-iso a x x)

  indexed-loop-equiv-refl : (a : A) (x : X a)
    → indexed-loop-equiv a x .fst refl ≡ refl
  indexed-loop-equiv-refl a x = refl

PF-indexed : {ℓ ℓ' : Level} (n : ℕ) {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ')
  → ((a : A) → PF n (X a)) → PF n (Σ A X)
PF-indexed zero finite X fibers = isFinSetΣ (_ , finite) (λ a → _ , fibers a)
PF-indexed (suc n) finite X fibers =
  isOfHLevelΣ (suc (suc (suc n)))
    (isOfHLevelPlus' {n = suc n} 2 (isFinSet→isSet finite))
    (λ a → PF-level {n = suc n} (fibers a)) ,
  (EquivPresIsFinSet
    (invEquiv (indexed-components-equiv (isFinSet→isSet finite) X))
    (isFinSetΣ (_ , finite)
      (λ a → _ , PF-components {n = suc n} (fibers a))) ,
   λ { (a , x) → PF-equiv {n = n}
     (indexed-loop-equiv (isFinSet→isSet finite) X a x)
     (PF-loop (fibers a) x) })
