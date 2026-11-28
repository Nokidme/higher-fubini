{-# OPTIONS --cubical --safe #-}
module LoopMassReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Nat as Nat
open import Cubical.Data.Nat.Order using (_>_; isProp≤)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Rationals.Base using (isSetℚ)
import Cubical.HITs.SetTruncation as ST
open import FiniteGroupoid using (PiFiniteGroupoid; loop-size; loop-size-positive)
open import GroupoidCardinality using (hcard; hcard-equivalence-invariant; ℚAdd)
open import FiniteEvaluation using (finiteSum-ext)
open import TwoFinite using (PiFinite2)
import FiniteHomSpaces as FH
import TotalPiFinite2 as TF
import FiniteSetGroupoidFubini as FSF
import LoopLiftCounting as LL
import LoopCardinality as LC
import MonodromyAction as MA
import FiniteTransporters as FT
import RationalCounting as RC
open import RationalFiniteSum using (rationalize-finite-sum)

private
  denominator-cong : (m d e : ℕ) (dp : d > 0) (ep : e > 0)
    → d ≡ e → RC.r m d dp ≡ RC.r m e ep
  denominator-cong m d e dp ep q = cong (λ z → RC.r m (fst z) (snd z))
    (Σ≡Prop (λ _ → isProp≤) q)

module _ {ℓ : Level} {B : Type ℓ} (base-fin : PiFinite2 B)
  (P : B → Type ℓ) (fiber-fin : (b : B) → PiFiniteGroupoid (P b))
  (b : B) (x : P b) where

  private
    lf = PiFinite2.finite-loop-groupoids base-fin b
    lifts = FH.LoopLift base-fin P fiber-fin b x
    total-lf = TF.total-loop-groupoid-finite base-fin P fiber-fin (b , x)
    α = MA.component-action P fiber-fin b
    gf = MA.fundamental-group-finite P fiber-fin b base-fin
    sf = PiFiniteGroupoid.finite-components (fiber-fin b)
    count = LL.loop-lift-count-class base-fin P fiber-fin b x
    Δ = LC.pi2-size b lf
    Δp = LC.pi2-positive b lf

  -- The one explicit premise here is the independently defined finite-set
  -- Fubini equality. All local finite support counting is already proved.
  abstract
    actual-loop-mass-from-fubini : FSF.FiniteSetFubiniStatement lf lifts
      → hcard total-lf ≡ RC.r
          (Nat._·_ (FT.stabilizer-count α gf sf ST.∣ x ∣₂)
            (loop-size (fiber-fin b) x)) Δ Δp
    actual-loop-mass-from-fubini fubini =
      sym (hcard-equivalence-invariant
        (FH.loop-data≃total-loop base-fin P fiber-fin b x)
        (FSF.total-pi-finite lf lifts) total-lf)
      ∙ fubini
      ∙ finiteSum-ext ℚAdd gf (ST.rec isSetℚ (FSF.fubini-summand lf lifts))
          (λ c → RC.r (count c) Δ Δp) compare-summands
      ∙ rationalize-finite-sum Δ Δp (_ , gf) count
      ∙ cong (λ n → RC.r n Δ Δp) (LL.loop-lift-cardinal-sum base-fin P fiber-fin b x)
      where
      compare-summands : (c : ST.∥ b ≡ b ∥₂)
        → ST.rec isSetℚ (FSF.fubini-summand lf lifts) c ≡ RC.r (count c) Δ Δp
      compare-summands = ST.elim (λ _ → isProp→isSet (isSetℚ _ _))
        (λ p → denominator-cong (LL.loop-lift-count base-fin P fiber-fin b x p)
          (loop-size lf p) Δ (loop-size-positive lf p) Δp
          (LC.double-loop-count-uniform b lf p))
