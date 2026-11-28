{-# OPTIONS --cubical --safe #-}
module FiniteIndexedTwo7 where

-- UNCHECKED DRAFT.  Main must typecheck this serially in AgdaLab before
-- promoting any theorem.  No browser, compiler, or check.sh was used here.
-- The base and fibers share ℓ, as required by WeightedFiniteFubini.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels using
  (is2GroupoidΣ; isGroupoid→is2Groupoid; isSet→isGroupoid)
open import Cubical.Data.FinSet.Base using
  (FinSet; isFinSet; isFinSet→isSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.Rationals.Base using (ℚ)
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (ℚAdd)
open import FiniteEvaluation using (finiteSum; finiteSum-ext)
open import OpaqueRationalSums using (qsum; qsum-β; qsum-ext)
open import WeightedFiniteFubini using (qsum-equiv; finite-fubini)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (hcard2; component-weight2; hcard2-structure-independent)
open import FiniteIndexedGeometry7 public using
  (indexed-components-equiv; indexed-components-β;
   indexed-components-inverse-β; indexed-loop-equiv;
   indexed-loop-equiv-refl)
open import FiniteIndexedWeights7 using (indexed-component-weight-agrees)

-- The helpers in this snapshot are called qsum-equiv and finite-fubini,
-- not finiteSumΣ.  These local bridges retain the requested finiteSum API
-- and cross the opaque qsum boundary only through its proved beta rule.
private
  finiteSum-equiv-ℚ : {ℓ : Level} {A B : Type ℓ}
    → (e : A ≃ B) (p : isFinSet A) (q : isFinSet B) (f : B → ℚ)
    → finiteSum ℚAdd q f ≡ finiteSum ℚAdd p (f ∘ e .fst)
  finiteSum-equiv-ℚ {A = A} {B = B} e p q f =
    sym (qsum-β (B , q) f)
    ∙ qsum-equiv e p q f
    ∙ qsum-β (A , p) (f ∘ e .fst)

  finiteSumΣ-ℚ : {ℓ : Level} (A : FinSet ℓ)
    (B : fst A → FinSet ℓ)
    (f : Σ[ a ∈ fst A ] fst (B a) → ℚ)
    → finiteSum ℚAdd (isFinSetΣ A B) f
      ≡ finiteSum ℚAdd (snd A)
          (λ a → finiteSum ℚAdd (snd (B a)) (λ b → f (a , b)))
  finiteSumΣ-ℚ A B f =
    sym (qsum-β ((Σ[ a ∈ fst A ] fst (B a)) , isFinSetΣ A B) f)
    ∙ finite-fubini A B f
    ∙ qsum-ext A
        (λ a → qsum (B a) (λ b → f (a , b)))
        (λ a → finiteSum ℚAdd (snd (B a)) (λ b → f (a , b)))
        (λ a → qsum-β (B a) (λ b → f (a , b)))
    ∙ qsum-β A
        (λ a → finiteSum ℚAdd (snd (B a)) (λ b → f (a , b)))

-- Finite actual components of the total.  EquivPresIsFinSet transfers
-- source finiteness along source≃target, hence the inverse equivalence.
indexed-total-components-finite : {ℓ : Level} {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fin : (a : A) → PiFinite2 (X a))
  → isFinSet ST.∥ Σ A X ∥₂
indexed-total-components-finite {A = A} finite X fin =
  EquivPresIsFinSet (invEquiv (indexed-components-equiv finite X))
    (isFinSetΣ (A , finite)
      (λ a → ST.∥ X a ∥₂ , PiFinite2.finite-components (fin a)))

-- Stable closure API.  Actual loop-groupoid witnesses are transported along
-- the actual loop equivalence; no loop count or mass theorem is a premise.
abstract
  indexed-total-finite : {ℓ : Level} {A : Type ℓ}
    (finite : isFinSet A) (X : A → Type ℓ)
    (fin : (a : A) → PiFinite2 (X a))
    → PiFinite2 (Σ A X)
  PiFinite2.two-type (indexed-total-finite finite X fin) =
    is2GroupoidΣ
      (isGroupoid→is2Groupoid (isSet→isGroupoid (isFinSet→isSet finite)))
      (λ a → PiFinite2.two-type (fin a))
  PiFinite2.finite-components (indexed-total-finite finite X fin) =
    indexed-total-components-finite finite X fin
  PiFinite2.finite-loop-groupoids (indexed-total-finite finite X fin) (a , x) =
    subst PiFiniteGroupoid (ua (indexed-loop-equiv finite X a x))
      (PiFinite2.finite-loop-groupoids (fin a) x)

-- Stable additivity API for the constructed witness.
indexed-total-cardinality : {ℓ : Level} {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fin : (a : A) → PiFinite2 (X a))
  → hcard2 (indexed-total-finite finite X fin)
    ≡ finiteSum ℚAdd finite (λ a → hcard2 (fin a))
indexed-total-cardinality {ℓ = ℓ} {A = A} finite X fin =
  finiteSum-equiv-ℚ
    {A = fst split-components} {B = ST.∥ Σ A X ∥₂}
    (invEquiv (indexed-components-equiv finite X))
    (snd split-components) (PiFinite2.finite-components total)
    (component-weight2 total)
  ∙ finiteSum-ext ℚAdd (snd split-components)
      pulled-weight fiber-weight
      (λ { (a , c) →
        indexed-component-weight-agrees finite X fin total a c })
  ∙ finiteSumΣ-ℚ (A , finite) fiber-components fiber-weight
  where
    total : PiFinite2 (Σ A X)
    total = indexed-total-finite finite X fin

    fiber-components : A → FinSet ℓ
    fiber-components a =
      ST.∥ X a ∥₂ , PiFinite2.finite-components (fin a)

    split-components : FinSet ℓ
    split-components =
      (Σ[ a ∈ A ] ST.∥ X a ∥₂) , isFinSetΣ (A , finite) fiber-components

    pulled-weight : fst split-components → ℚ
    pulled-weight = component-weight2 total
      ∘ invEquiv (indexed-components-equiv finite X) .fst

    fiber-weight : fst split-components → ℚ
    fiber-weight (a , c) = component-weight2 (fin a) c

-- A separately supplied total witness is handled solely by the accepted
-- structure-independence theorem, rather than by another witness choice.
indexed-total-cardinality-for : {ℓ : Level} {A : Type ℓ}
  (finite : isFinSet A) (X : A → Type ℓ)
  (fin : (a : A) → PiFinite2 (X a))
  (total : PiFinite2 (Σ A X))
  → hcard2 total ≡ finiteSum ℚAdd finite (λ a → hcard2 (fin a))
indexed-total-cardinality-for finite X fin total =
  hcard2-structure-independent total (indexed-total-finite finite X fin)
  ∙ indexed-total-cardinality finite X fin
