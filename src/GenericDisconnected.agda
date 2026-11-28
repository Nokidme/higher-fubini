{-# OPTIONS --cubical --safe #-}
module GenericDisconnected where

-- This is a dimension-independent reduction, not a closed Fubini theorem.
-- Its only Fubini premise is the connected-base theorem at the same stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import OpaqueRationalSums using (qsum; qsum-ext)
open import GenericFinite
open import GenericCardinality
open import GenericGeometryComponents
open import GenericGeometryIndexed using (PF-indexed)
open import GenericComponentsCardinality
open import GenericIndexedCardinality
open import GenericFubiniInterface

module _ {ℓ : Level} (n : ℕ) (connected-fubini : ConnectedStatement ℓ n)
  {B : Type ℓ} (β : PF (suc n) B) (P : B → Type ℓ)
  (φ : (b : B) → PF n (P b)) where

  private
    C : Type ℓ
    C = ST.∥ B ∥₂

    restricted-family : (c : C) → component B c → Type ℓ
    restricted-family c u = P (fst u)

    restricted-finite : (c : C) (u : component B c)
      → PF n (restricted-family c u)
    restricted-finite c u = φ (fst u)

    component-total : C → Type ℓ
    component-total c = Σ (component B c) (restricted-family c)

    summand : C → ℚ
    summand c = Rat._·_ (fiberMass n β P φ c)
      (componentWeightN {n = n} β c)

    ComponentResult : (c : C) → Type ℓ
    ComponentResult c = Σ[ tf ∈ PF (suc n) (component-total c) ]
      (hcardN (suc n) tf ≡ summand c)

    component-result-isProp : (c : C) → isProp (ComponentResult c)
    component-result-isProp c = isPropΣ (PF-isProp (suc n))
      (λ _ → isSetℚ _ _)

    pointed-component-result : (c : C) → component B c → ComponentResult c
    pointed-component-result c u = original .fst , original .snd
      ∙ cong₂ Rat._·_
          (cong (fiberMass n β P φ) (snd u))
          (component-hcardN n β c)
      where
      original = connected-fubini (PF-component (suc n) β c) u
        (component-connected B c) (restricted-family c) (restricted-finite c)

    -- Elimination is into the proposition consisting of finiteness and the
    -- rational formula.  It does not select a component representative.
    component-result : (c : C) → ComponentResult c
    component-result c = PT.rec (component-result-isProp c)
      (pointed-component-result c) (component-merely-inhabited B c)

    component-total-finite : (c : C) → PF (suc n) (component-total c)
    component-total-finite c = component-result c .fst

    split-total-finite : PF (suc n) (Σ C component-total)
    split-total-finite = PF-indexed (suc n)
      (PF-components {n = suc n} β) component-total component-total-finite

    total-decomposition-iso : Iso (Σ B P) (Σ C component-total)
    Iso.fun total-decomposition-iso (b , x) = ST.∣ b ∣₂ , ((b , refl) , x)
    Iso.inv total-decomposition-iso (c , ((b , q) , x)) = b , x
    Iso.rightInv total-decomposition-iso (c , ((b , q) , x)) i =
      q i , ((b , λ j → q (i ∧ j)) , x)
    Iso.leftInv total-decomposition-iso (b , x) = refl

    total-decomposition : (Σ B P) ≃ (Σ C component-total)
    total-decomposition = isoToEquiv total-decomposition-iso

  disconnected-total-finite : PF (suc n) (Σ B P)
  disconnected-total-finite = PF-equiv {n = suc n}
    (invEquiv total-decomposition) split-total-finite

  disconnected-constructed-formula : hcardN (suc n) disconnected-total-finite
    ≡ fubiniRHS n β P φ
  disconnected-constructed-formula =
    hcardN-equiv {n = suc n} total-decomposition
      disconnected-total-finite split-total-finite
    ∙ indexed-hcardN n (PF-components {n = suc n} β)
        component-total component-total-finite
    ∙ qsum-ext (C , PF-components {n = suc n} β)
        (λ c → hcardN (suc n) (component-total-finite c))
        summand (λ c → component-result c .snd)

  disconnected-fibration-formula : (total-fin : PF (suc n) (Σ B P))
    → hcardN (suc n) total-fin ≡ fubiniRHS n β P φ
  disconnected-fibration-formula total-fin =
    hcardN-independent {n = suc n} total-fin disconnected-total-finite
    ∙ disconnected-constructed-formula

  disconnected-fibration-theorem : FubiniConclusion n β P φ
  disconnected-fibration-theorem = disconnected-total-finite ,
    disconnected-constructed-formula

connected-to-general : {ℓ : Level} (n : ℕ)
  → ConnectedStatement ℓ n → FubiniStatement ℓ n
connected-to-general n connected-fubini β P φ =
  disconnected-fibration-theorem n connected-fubini β P φ
