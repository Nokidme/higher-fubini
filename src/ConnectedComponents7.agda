{-# OPTIONS --cubical --safe #-}
module ConnectedComponents7 where

-- UNCHECKED PROOF DRAFT: main-agent AgdaLab checking is required.
-- Source API inspected against Cubical commit
-- d69d74c8da03c70325718f96d578d51b622e1dbf.
-- No representatives are selected from propositional truncations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
  using (_≃_; invEquiv; equivToIso)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Sigma.Properties
  using (Σ≡Prop; isEmbeddingFstΣProp)
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import TwoCardinality
  using (point-weight2; component-weight2; component-weight2-β;
         loop-component-count; loop-component-count-positive;
         identity-2-loop-count; hcard2; hcard2-connected)
import RationalCounting as RC

-- The literal fiber of the canonical map X → π₀ X.
component : {ℓ : Level} (X : Type ℓ) → ST.∥ X ∥₂ → Type ℓ
component X c = Σ[ x ∈ X ] (ST.∣ x ∣₂ ≡ c)

component-fiber-isProp : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (x : X) → isProp (ST.∣ x ∣₂ ≡ c)
component-fiber-isProp X c x = ST.squash₂ ST.∣ x ∣₂ c

-- Set-truncation induction into a proposition, not into component X c.
component-merely-inhabited : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → PT.∥ component X c ∥₁
component-merely-inhabited X =
  ST.elim (λ _ → isProp→isSet PT.isPropPropTrunc)
    (λ x → PT.∣ x , refl ∣₁)

-- Projection on paths has literally the function cong fst.  In particular,
-- its action on the identity path is definitionally the identity path.
component-path-equiv : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (u v : component X c)
  → (u ≡ v) ≃ (fst u ≡ fst v)
component-path-equiv X c u v =
  (λ p → cong fst p) ,
  isEmbeddingFstΣProp (component-fiber-isProp X c) {u = u} {v = v}

component-loop-equiv : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) (u : component X c)
  → (u ≡ u) ≃ (fst u ≡ fst u)
component-loop-equiv X c u = component-path-equiv X c u u

-- Two points in one component have merely equal first projections.
-- Mere path elimination here targets an equality in a set, hence a prop.
component-trunc-isProp : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → isProp ST.∥ component X c ∥₂
component-trunc-isProp X c =
  ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    (λ u v → PT.rec (ST.squash₂ _ _)
      (λ p → cong ST.∣_∣₂
        (Σ≡Prop (component-fiber-isProp X c) {u = u} {v = v} p))
      (Iso.fun ST.PathIdTrunc₀Iso (snd u ∙ sym (snd v))))

-- Contractibility is itself a proposition.  This is the only use of mere
-- inhabitation in the construction of the center, and it selects no point.
component-connected : {ℓ : Level} (X : Type ℓ)
  (c : ST.∥ X ∥₂) → isContr ST.∥ component X c ∥₂
component-connected X c =
  PT.rec isPropIsContr
    (λ u → ST.∣ u ∣₂ , component-trunc-isProp X c ST.∣ u ∣₂)
    (component-merely-inhabited X c)

-- General same-universe groupoid-finiteness transfer.  The whole intrinsic
-- record is transported; no cardinality equation is assumed.
groupoid-finite-transfer : {ℓ : Level} {A B : Type ℓ}
  → A ≃ B → PiFiniteGroupoid A → PiFiniteGroupoid B
groupoid-finite-transfer e fin = transport (cong PiFiniteGroupoid (ua e)) fin

abstract
  component-finite : {ℓ : Level} {X : Type ℓ}
    (fin : PiFinite2 X) (c : ST.∥ X ∥₂) → PiFinite2 (component X c)
  PiFinite2.two-type (component-finite {X = X} fin c) =
    is2GroupoidΣ (PiFinite2.two-type fin)
      (λ x → isOfHLevelPlus {n = 1} 3 (component-fiber-isProp X c x))
  PiFinite2.finite-components (component-finite {X = X} fin c) =
    isContr→isFinSet (component-connected X c)
  PiFinite2.finite-loop-groupoids (component-finite {X = X} fin c) u =
    groupoid-finite-transfer (invEquiv (component-loop-equiv X c u))
      (PiFinite2.finite-loop-groupoids fin (fst u))

-- Proof-irrelevance of the positive denominator makes rational counts
-- insensitive to which positivity witness a finite structure produced.
private
  component-denominator-cong : (m d e : ℕ) (dp : d > 0) (ep : e > 0)
    → d ≡ e → RC.r m d dp ≡ RC.r m e ep
  component-denominator-cong m d e dp ep q =
    cong (λ z → RC.r m (fst z) (snd z))
      (Σ≡Prop (λ _ → isProp≤) q)

module _ {ℓ : Level} {X : Type ℓ} (fin : PiFinite2 X)
  (c : ST.∥ X ∥₂) where

  private
    cf : PiFinite2 (component X c)
    cf = component-finite fin c

  component-loop-component-count : (u : component X c)
    → loop-component-count cf u ≡ loop-component-count fin (fst u)
  component-loop-component-count u =
    cardEquiv
      (_ , PiFiniteGroupoid.finite-components
        (PiFinite2.finite-loop-groupoids cf u))
      (_ , PiFiniteGroupoid.finite-components
        (PiFinite2.finite-loop-groupoids fin (fst u)))
      PT.∣ isoToEquiv
        (ST.setTruncIso (equivToIso (component-loop-equiv X c u))) ∣₁

  component-identity-2-loop-count : (u : component X c)
    → identity-2-loop-count cf u ≡ identity-2-loop-count fin (fst u)
  component-identity-2-loop-count u =
    cardEquiv
      (_ , PiFiniteGroupoid.finite-loops
        (PiFinite2.finite-loop-groupoids cf u) refl)
      (_ , PiFiniteGroupoid.finite-loops
        (PiFinite2.finite-loop-groupoids fin (fst u)) refl)
      PT.∣ congEquiv {x = refl} {y = refl}
        (component-loop-equiv X c u) ∣₁

  component-point-weight2 : (u : component X c)
    → point-weight2 (component-finite fin c) u ≡ point-weight2 fin (fst u)
  component-point-weight2 u =
    cong (λ n → RC.r n (loop-component-count cf u)
      (loop-component-count-positive cf u))
      (component-identity-2-loop-count u)
    ∙ component-denominator-cong (identity-2-loop-count fin (fst u))
      (loop-component-count cf u) (loop-component-count fin (fst u))
      (loop-component-count-positive cf u)
      (loop-component-count-positive fin (fst u))
      (component-loop-component-count u)

  -- w_X(c) is TwoCardinality.component-weight2 fin c.  Eliminate the mere
  -- point only into this rational equality (a proposition), never into ℚ.
  component-cardinality :
    hcard2 (component-finite fin c) ≡ component-weight2 fin c
  component-cardinality =
    PT.rec (isSetℚ _ _)
      (λ u → hcard2-connected cf u (component-connected X c)
        ∙ component-point-weight2 u
        ∙ sym (component-weight2-β fin (fst u))
        ∙ cong (component-weight2 fin) (snd u))
      (component-merely-inhabited X c)

-- Canonical decomposition.  Its forward map is x ↦ (∣x∣₂ , (x , refl));
-- its inverse just forgets the component label and its equality witness.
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
