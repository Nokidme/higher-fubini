{-# OPTIONS --cubical --safe #-}
module TrivialMass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Algebra.Group.Base
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (isInhab→card>0)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import ActionGroupoid using (Action; act; act-id; act-comp; Stabilizer)
open import ActionWeights
open import GroupoidCardinality
open import FiniteEvaluation
open import FiniteDescent using (cardOf-equiv)
open import PiFiniteAction using (action-pi-finite)
import FiniteTransporters as FT
import FiniteOrbits as FO
import FiniteSums as FS
import RationalCounting as RC

trivial-action : {ℓG ℓS : Level} (G : Group ℓG) (S : Type ℓS) → Action G S
act (trivial-action G S) g x = x
act-id (trivial-action G S) x = refl
act-comp (trivial-action G S) g h x = refl

module _ {ℓG ℓS : Level} (G : Group ℓG) {S : Type ℓS}
         (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    α = trivial-action G S
    module Gr = GroupStr (snd G)
    fin = action-pi-finite α gFin sFin
    orbFin = FO.orbits-finite α gFin sFin
  group-positive = isInhab→card>0 (⟨ G ⟩ , gFin) PT.∣ Gr.1g ∣₁
  stabilizer≃group : (x : S) → Stabilizer α x ≃ ⟨ G ⟩
  stabilizer≃group x = isoToEquiv (iso fst (λ g → g , refl) (λ _ → refl)
    (λ t → Σ≡Prop (λ _ → isFinSet→isSet sFin _ _) refl))
  stabilizer-size : (x : S) → FT.stabilizer-count α gFin sFin x ≡ fst gFin
  stabilizer-size x = cardOf-equiv (stabilizer≃group x)
    (FT.stabilizer-finite α gFin sFin x) gFin
  trivial-orbits≃set : FO.OrbitSet α gFin sFin ≃ S
  trivial-orbits≃set = isoToEquiv (iso
    (SQ.rec (isFinSet→isSet sFin) (λ x → x)
      (λ x y → PT.rec (isFinSet→isSet sFin x y) snd))
    SQ.[_] (λ _ → refl)
    (SQ.elimProp (λ q → SQ.squash/ _ _) (λ _ → refl)))
  trivial-orbit-count : fst orbFin ≡ fst sFin
  trivial-orbit-count = cardOf-equiv trivial-orbits≃set orbFin sFin
  trivial-weight-constant : (o : FO.OrbitSet α gFin sFin)
    → orbit-weight α gFin sFin o ≡ reciprocal (fst gFin) group-positive
  trivial-weight-constant = SQ.elimProp (λ o → isSetℚ _ _)
    (λ x → orbit-weight-β α gFin sFin x
      ∙ reciprocal-cong (FT.stabilizer-positive α gFin sFin x) group-positive
        (stabilizer-size x))

  -- General trivial actions: exact intrinsic cardinality, including S empty.
  trivial-hcard-repeat : hcard fin ≡
    FS.repeat ℚAdd (fst sFin) (reciprocal (fst gFin) group-positive)
  trivial-hcard-repeat = hcard-as-orbit-sum α gFin sFin
    ∙ finiteSum-ext ℚAdd orbFin (orbit-weight α gFin sFin)
      (λ _ → reciprocal (fst gFin) group-positive) trivial-weight-constant
    ∙ finiteSum-const ℚAdd orbFin (reciprocal (fst gFin) group-positive)
    ∙ cong (λ n → FS.repeat ℚAdd n (reciprocal (fst gFin) group-positive))
      trivial-orbit-count

  trivial-action-mass : hcard fin ≡ RC.r (fst sFin) (fst gFin) group-positive
  trivial-action-mass = trivial-hcard-repeat
    ∙ RC.repeat-reciprocal (fst sFin) (fst gFin) group-positive
