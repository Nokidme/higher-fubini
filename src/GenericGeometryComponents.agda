{-# OPTIONS --cubical --safe #-}
module GenericGeometryComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (Σ≡Prop; isEmbeddingFstΣProp)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡)
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import GenericFinite
open import GenericGeometryIndexed using (PF-indexed)

component : {ℓ : Level} (X : Type ℓ) → ST.∥ X ∥₂ → Type ℓ
component X c = Σ[ x ∈ X ] (ST.∣ x ∣₂ ≡ c)

component-fiber-isProp : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (x : X) → isProp (ST.∣ x ∣₂ ≡ c)
component-fiber-isProp X c x = ST.squash₂ ST.∣ x ∣₂ c

component-merely-inhabited : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → PT.∥ component X c ∥₁
component-merely-inhabited X =
  ST.elim (λ _ → isProp→isSet PT.isPropPropTrunc)
    (λ x → PT.∣ x , refl ∣₁)

component-path-equiv : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (u v : component X c)
  → (u ≡ v) ≃ (fst u ≡ fst v)
component-path-equiv X c u v = (λ p → cong fst p) ,
  isEmbeddingFstΣProp (component-fiber-isProp X c) {u = u} {v = v}

component-loop-equiv : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (u : component X c)
  → (u ≡ u) ≃ (fst u ≡ fst u)
component-loop-equiv X c u = component-path-equiv X c u u

component-trunc-isProp : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → isProp ST.∥ component X c ∥₂
component-trunc-isProp X c =
  ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    (λ u v → PT.rec (ST.squash₂ _ _)
      (λ p → cong ST.∣_∣₂
        (Σ≡Prop (component-fiber-isProp X c) {u = u} {v = v} p))
      (Iso.fun ST.PathIdTrunc₀Iso (snd u ∙ sym (snd v))))

-- We eliminate mere inhabitation into isContr of the set truncation, a
-- proposition.  No representative of the untruncated component is chosen.
component-connected : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → isContr ST.∥ component X c ∥₂
component-connected X c = PT.rec isPropIsContr
  (λ u → ST.∣ u ∣₂ , component-trunc-isProp X c ST.∣ u ∣₂)
  (component-merely-inhabited X c)

PF-component : {ℓ : Level} (n : ℕ) {X : Type ℓ}
  → PF n X → (c : ST.∥ X ∥₂) → PF n (component X c)
PF-component zero {X = X} finite c = isFinSetΣ (X , finite)
  (λ x → _ , isFinSet≡ (_ , PF-components {n = zero} finite) ST.∣ x ∣₂ c)
PF-component (suc n) {X = X} finite c =
  isOfHLevelΣ (suc (suc (suc n))) (PF-level {n = suc n} finite)
    (λ x → isProp→isOfHLevelSuc (suc (suc n))
      (component-fiber-isProp X c x)) ,
  (isContr→isFinSet (component-connected X c) ,
   λ u → PF-equiv {n = n} (invEquiv (component-loop-equiv X c u))
     (PF-loop finite (fst u)))

components-total-iso : {ℓ : Level} (X : Type ℓ)
  → Iso X (Σ[ c ∈ ST.∥ X ∥₂ ] component X c)
Iso.fun (components-total-iso X) x = ST.∣ x ∣₂ , (x , refl)
Iso.inv (components-total-iso X) (c , (x , q)) = x
Iso.rightInv (components-total-iso X) (c , (x , q)) i =
  q i , (x , λ j → q (i ∧ j))
Iso.leftInv (components-total-iso X) x = refl

components-total-equiv : {ℓ : Level} (X : Type ℓ)
  → X ≃ (Σ[ c ∈ ST.∥ X ∥₂ ] component X c)
components-total-equiv X = isoToEquiv (components-total-iso X)

-- The converse direction uses only the independent finite-set-indexed
-- closure, not a general dependent finiteness/Fubini theorem.
PF-from-components : {ℓ : Level} (n : ℕ) {X : Type ℓ}
  → isFinSet ST.∥ X ∥₂
  → ((c : ST.∥ X ∥₂) → PF n (component X c)) → PF n X
PF-from-components n {X = X} finite fibers = PF-equiv {n = n}
  (invEquiv (components-total-equiv X))
  (PF-indexed n finite (component X) fibers)
