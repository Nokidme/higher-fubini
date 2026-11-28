{-# OPTIONS --cubical --safe #-}
module ActionWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Group.Base
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Rationals.Base using (ℚ; [_/_])
open import Cubical.Data.FinSet.Base
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import FiniteDescent using (cardOf-equiv)
open import FiniteGroupoid
open import GroupoidCardinality
open import ActionGroupoid using (Action; ActionQuotient; orbit; Stabilizer)
open import ActionPaths using (path-transporter-equiv)
open import PiFiniteAction using (action-pi-finite)
import FiniteTransporters as FT
import FiniteOrbits as FO
import FiniteSums as FS
open import BigSumReindex using (commMonoid-bigSum-reindex)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as SQ

reciprocal : (n : ℕ) → n > 0 → ℚ
reciprocal n p = [ pos 1 / positive-denominator n p ]
reciprocal-cong : {m n : ℕ} (p : m > 0) (q : n > 0)
  → m ≡ n → reciprocal m p ≡ reciprocal n q
reciprocal-cong p q e = cong (λ z → reciprocal (fst z) (snd z))
  (Σ≡Prop (λ _ → isProp≤) e)

module _ {ℓG ℓS : Level} {G : Group ℓG} {S : Type ℓS}
         (α : Action G S) (gFin : isFinSet ⟨ G ⟩) (sFin : isFinSet S) where
  private
    fin = action-pi-finite α gFin sFin
    of = FO.orbits-finite α gFin sFin
  stabilizer-weight : S → ℚ
  stabilizer-weight x = reciprocal (FT.stabilizer-count α gFin sFin x)
    (FT.stabilizer-positive α gFin sFin x)

  represented-loop-count : (x : S)
    → loop-size fin (orbit α x) ≡ FT.stabilizer-count α gFin sFin x
  represented-loop-count x = cardOf-equiv
    (path-transporter-equiv α (isFinSet→isSet sFin) x x)
    (PiFiniteGroupoid.finite-loops fin (orbit α x))
    (FT.stabilizer-finite α gFin sFin x)

  represented-weight : (x : S)
    → point-weight fin (orbit α x) ≡ stabilizer-weight x
  represented-weight x = reciprocal-cong
    (loop-size-positive fin (orbit α x))
    (FT.stabilizer-positive α gFin sFin x) (represented-loop-count x)

  orbit-weight : FO.OrbitSet α gFin sFin → ℚ
  orbit-weight o = component-weight fin (FO.orbits-to-components α gFin sFin o)
  orbit-weight-β : (x : S) → orbit-weight SQ.[ x ] ≡ stabilizer-weight x
  orbit-weight-β = represented-weight

  -- This is a proved change of finite index set, not a definition by fiat.
  hcard-as-orbit-sum : hcard fin ≡ sumFinite of orbit-weight
  hcard-as-orbit-sum = FS.weightedSum-equiv-finset ℚAdd
    (commMonoid-bigSum-reindex ℚAdd)
    (invEquiv (FO.components-equiv-orbits α gFin sFin)) of (component-weight fin)

  -- General |S|/|G| still requires orbit--stabilizer plus finite Fubini.
