{-# OPTIONS --cubical --safe #-}
module DisconnectedFibration7 where

-- Draft until the main AgdaLab endpoint has been checked.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import FiniteGroupoid using (PiFiniteGroupoid)
open import GroupoidCardinality using (hcard; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import TwoFinite using (PiFinite2; piFinite2-isProp)
open import TwoCardinality using
  (hcard2; component-weight2; hcard2-equivalence-invariant;
   hcard2-structure-independent)
open import HigherFibration6 using (higher-fibration-theorem)
open import ConnectedComponents7 using
  (component; component-merely-inhabited; component-connected;
   component-finite; component-cardinality)
open import FiniteIndexedTwo7 using
  (indexed-total-finite; indexed-total-cardinality)
import DisconnectedFibrationInterface7 as D

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b)) where

  private
    C : Type ℓ
    C = ST.∥ B ∥₂

    restricted-family : (c : C) → component B c → Type ℓ
    restricted-family c u = P (fst u)

    restricted-finite : (c : C) (u : component B c)
      → PiFiniteGroupoid (restricted-family c u)
    restricted-finite c u = fiber-fin (fst u)

    component-total : C → Type ℓ
    component-total c = Σ (component B c) (restricted-family c)

    ComponentResult : (c : C) → Type ℓ
    ComponentResult c = Σ[ tf ∈ PiFinite2 (component-total c) ]
      (hcard2 tf ≡ D.weighted-summand base-fin P fiber-fin c)

    component-result-isProp : (c : C) → isProp (ComponentResult c)
    component-result-isProp c = isPropΣ piFinite2-isProp
      (λ _ → isSetℚ _ _)

    pointed-component-result : (c : C) → component B c → ComponentResult c
    pointed-component-result c u = original .fst , original .snd
      ∙ cong₂ Rat._·_
          (sym (D.fiber-cardinality-β base-fin P fiber-fin (fst u))
            ∙ cong (D.fiber-cardinality base-fin P fiber-fin) (snd u))
          (component-cardinality base-fin c)
      where
      original = higher-fibration-theorem (component-finite base-fin c) u
        (component-connected B c) (restricted-family c) (restricted-finite c)

    -- The result packet is a proposition, including its finite-data field.
    -- No point is selected from the component into an arbitrary data type.
    component-result : (c : C) → ComponentResult c
    component-result c = PT.rec (component-result-isProp c)
      (pointed-component-result c) (component-merely-inhabited B c)

    component-total-finite : (c : C) → PiFinite2 (component-total c)
    component-total-finite c = component-result c .fst

    split-total-finite : PiFinite2 (Σ C component-total)
    split-total-finite = indexed-total-finite
      (PiFinite2.finite-components base-fin) component-total component-total-finite

    total-decomposition-iso : Iso (Σ B P) (Σ C component-total)
    Iso.fun total-decomposition-iso (b , x) = ST.∣ b ∣₂ , ((b , refl) , x)
    Iso.inv total-decomposition-iso (c , ((b , q) , x)) = b , x
    Iso.rightInv total-decomposition-iso (c , ((b , q) , x)) i =
      q i , ((b , λ j → q (i ∧ j)) , x)
    Iso.leftInv total-decomposition-iso (b , x) = refl

    total-decomposition : (Σ B P) ≃ (Σ C component-total)
    total-decomposition = isoToEquiv total-decomposition-iso

  abstract
    disconnected-total-finite : PiFinite2 (Σ B P)
    disconnected-total-finite = subst PiFinite2 (ua (invEquiv total-decomposition))
      split-total-finite

  private
    constructed-formula : hcard2 disconnected-total-finite
      ≡ D.disconnected-rhs base-fin P fiber-fin
    constructed-formula =
      hcard2-equivalence-invariant total-decomposition
        disconnected-total-finite split-total-finite
      ∙ indexed-total-cardinality (PiFinite2.finite-components base-fin)
          component-total component-total-finite
      ∙ finiteSum-ext ℚAdd (PiFinite2.finite-components base-fin)
          (λ c → hcard2 (component-total-finite c))
          (D.weighted-summand base-fin P fiber-fin)
          (λ c → component-result c .snd)

  disconnected-fibration-formula : (total-fin : PiFinite2 (Σ B P))
    → hcard2 total-fin ≡ D.disconnected-rhs base-fin P fiber-fin
  disconnected-fibration-formula total-fin =
    hcard2-structure-independent total-fin disconnected-total-finite
    ∙ constructed-formula

  disconnected-fibration-theorem : D.DisconnectedConclusion base-fin P fiber-fin
  disconnected-fibration-theorem = disconnected-total-finite , constructed-formula
