{-# OPTIONS --cubical --safe #-}
module FiniteIndexedWeights7 where

-- UNCHECKED DRAFT.  No compiler has been run.  The only numerical facts
-- below are consequences of equivalences of actual finite spaces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.HITs.SetTruncation as ST

open import FiniteDescent using (cardOf-equiv)
open import FiniteGroupoid using (PiFiniteGroupoid)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (loop-component-count; loop-component-count-positive;
   identity-2-loop-count; point-weight2; component-weight2;
   component-weight2-β)
import RationalCounting as RC
open import FiniteIndexedGeometry7

private
  ratio-from-count-paths : (m n d e : ℕ) (dp : d > 0) (ep : e > 0)
    → m ≡ n → d ≡ e → RC.r m d dp ≡ RC.r n e ep
  ratio-from-count-paths m n d e dp ep numerator denominator =
    cong (λ k → RC.r k d dp) numerator
    ∙ cong (λ z → RC.r n (fst z) (snd z))
        (Σ≡Prop {B = λ k → k > 0} (λ k → isProp≤)
          {u = d , dp} {v = e , ep} denominator)

module _ {ℓ : Level} {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fin : (a : A) → PiFinite2 (X a))
  (total : PiFinite2 (Σ A X)) where

  -- These statements accept any supplied total witness.  Cardinality of
  -- isFinSet is its first projection (Cubical.Data.FinSet.Base.card).
  indexed-loop-component-count-agrees : (a : A) (x : X a)
    → loop-component-count total (a , x)
      ≡ loop-component-count (fin a) x
  indexed-loop-component-count-agrees a x = sym (cardOf-equiv
    (isoToEquiv (ST.setTruncIso
      (indexed-fiber-path-iso finite X a x x)))
    (PiFiniteGroupoid.finite-components
      (PiFinite2.finite-loop-groupoids (fin a) x))
    (PiFiniteGroupoid.finite-components
      (PiFinite2.finite-loop-groupoids total (a , x))))

  indexed-identity-2-loop-count-agrees : (a : A) (x : X a)
    → identity-2-loop-count total (a , x)
      ≡ identity-2-loop-count (fin a) x
  indexed-identity-2-loop-count-agrees a x = sym (cardOf-equiv
    (congEquiv {x = refl {x = x}} {y = refl {x = x}}
      (indexed-loop-equiv finite X a x))
    (PiFiniteGroupoid.finite-loops
      (PiFinite2.finite-loop-groupoids (fin a) x) refl)
    (PiFiniteGroupoid.finite-loops
      (PiFinite2.finite-loop-groupoids total (a , x)) refl))

  -- congEquiv targets refl=refl because indexed-loop-equiv sends refl
  -- definitionally to refl.  Positivity proofs may differ; isProp≤ removes
  -- that difference inside the ratio helper without imposing any size.
  indexed-point-weight-agrees : (a : A) (x : X a)
    → point-weight2 total (a , x) ≡ point-weight2 (fin a) x
  indexed-point-weight-agrees a x = ratio-from-count-paths
    (identity-2-loop-count total (a , x))
    (identity-2-loop-count (fin a) x)
    (loop-component-count total (a , x))
    (loop-component-count (fin a) x)
    (loop-component-count-positive total (a , x))
    (loop-component-count-positive (fin a) x)
    (indexed-identity-2-loop-count-agrees a x)
    (indexed-loop-component-count-agrees a x)

  -- No representative of a component is selected: eliminate into an
  -- equality in ℚ, which is a proposition and hence a set.
  indexed-component-weight-agrees : (a : A) (c : ST.∥ X a ∥₂)
    → component-weight2 total
        (invEq (indexed-components-equiv finite X) (a , c))
      ≡ component-weight2 (fin a) c
  indexed-component-weight-agrees a = ST.elim
    (λ c → isProp→isSet (isSetℚ
      (component-weight2 total
        (invEq (indexed-components-equiv finite X) (a , c)))
      (component-weight2 (fin a) c)))
    (λ x →
      cong (component-weight2 total)
        (indexed-components-inverse-β finite X a x)
      ∙ component-weight2-β total (a , x)
      ∙ indexed-point-weight-agrees a x
      ∙ sym (component-weight2-β (fin a) x))
