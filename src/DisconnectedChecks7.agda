{-# OPTIONS --cubical --safe #-}
module DisconnectedChecks7 where

-- UNVERIFIED DRAFT: for main's serial AgdaLab/HomotopyCardinality check.
-- No browser, Agda compiler, check.sh, backend change, or accepted-source
-- edit was used in drafting this module.  Its extension dependencies must
-- themselves be accepted before these regressions count as verified.
-- Every finite-groupoid witness below has only intrinsic geometric fields.
-- In particular, neither the heterogeneous mass 3 nor the empty mass 0 is
-- a premise, a postulate, or a field of a finiteness record.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→isGroupoid; isContr→isContrPath)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (isSetBool; false≢true)
open import Cubical.Data.Unit using (Unit; isContrUnit; isSetUnit)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.NatPlusOne.Base using (1+_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using
  (EquivPresIsFinSet; isFinSetUnit; isFinSetBool; isFinSetFin;
   isContr→isFinSet)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Data.Rationals.Base using (ℚ; isSetℚ; [_/_])
import Cubical.Data.Rationals.Properties as Rat
import Cubical.HITs.SetTruncation as ST

open import FiniteGroupoid using
  (PiFiniteGroupoid; loop-size; loop-size-positive;
   point-weight; component-weight)
open import GroupoidCardinality using (hcard; sumFinite; ℚAdd)
open import FiniteDescent using (cardOf-equiv)
open import FiniteEvaluation using
  (finiteSum-Bool; finiteSum-ext; finiteSum-const; finiteSum-empty)
open import OpaqueRationalSums using (qsum; qsum-β)
open import WeightedFiniteFubini using (qsum-equiv)
open import BasicCardinality using (one; zeroQ; hcard-contractible)
open import LoopCardinality using (reciprocal-cong)
open import TwoFinite using (PiFinite2)
open import TwoCardinality using
  (hcard2; point-weight2; component-weight2; component-weight2-β)
open import MonodromyChecks using (bool-groupoid)
import LowerCompatibility as LC
import RationalCounting as RC
import FiniteSums as FS
import DisconnectedFibrationInterface7 as D
import DisconnectedFibration7 as D2

-- Small arithmetic boundaries: use the proved quotient equality r-add,
-- rather than a guessed normalization of a large closed finite witness.
two : ℚ
two = [ pos 2 / (1+ 0) ]

three : ℚ
three = [ pos 3 / (1+ 0) ]

abstract
  one-plus-two-is-three : Rat._+_ one two ≡ three
  one-plus-two-is-three = RC.r-add 1 2 1 (suc-≤-suc zero-≤)

  repeat-one-twice : FS.repeat ℚAdd 2 one ≡ two
  repeat-one-twice = RC.repeat-reciprocal 2 1 (suc-≤-suc zero-≤)

-- The Unit fiber is constructed locally, without touching baseline helpers.
unit-groupoid : PiFiniteGroupoid Unit
PiFiniteGroupoid.groupoid unit-groupoid = isSet→isGroupoid isSetUnit
PiFiniteGroupoid.finite-components unit-groupoid = EquivPresIsFinSet
  (invEquiv (ST.setTruncIdempotent≃ isSetUnit)) isFinSetUnit
PiFiniteGroupoid.finite-loops unit-groupoid x =
  isContr→isFinSet (isContr→isContrPath isContrUnit x x)

-- Promote exactly the existing MonodromyChecks.bool-groupoid witness.
bool-base : PiFinite2 Bool
bool-base = LC.groupoid-as-two-finite bool-groupoid

abstract
  unit-fiber-cardinality-one : hcard unit-groupoid ≡ one
  unit-fiber-cardinality-one = hcard-contractible unit-groupoid isContrUnit

  bool-loop-count-one : (b : Bool) → loop-size bool-groupoid b ≡ 1
  bool-loop-count-one b = isContr→card≡1
    (_ , PiFiniteGroupoid.finite-loops bool-groupoid b)
    (refl , isSetBool b b refl)

  bool-point-weight-one : (b : Bool) → point-weight bool-groupoid b ≡ one
  bool-point-weight-one b = reciprocal-cong
    (loop-size-positive bool-groupoid b) (suc-≤-suc zero-≤)
    (bool-loop-count-one b)

  bool-component-weight-one : (c : ST.∥ Bool ∥₂)
    → component-weight bool-groupoid c ≡ one
  bool-component-weight-one = ST.elim
    (λ _ → isProp→isSet (isSetℚ _ _)) bool-point-weight-one

  bool-component-count-two :
    fst (PiFiniteGroupoid.finite-components bool-groupoid) ≡ 2
  bool-component-count-two = cardOf-equiv
    (ST.setTruncIdempotent≃ isSetBool)
    (PiFiniteGroupoid.finite-components bool-groupoid) isFinSetBool

  bool-fiber-cardinality-two : hcard bool-groupoid ≡ two
  bool-fiber-cardinality-two = finiteSum-ext ℚAdd
      (PiFiniteGroupoid.finite-components bool-groupoid)
      (component-weight bool-groupoid) (λ _ → one)
      bool-component-weight-one
    ∙ finiteSum-const ℚAdd
        (PiFiniteGroupoid.finite-components bool-groupoid) one
    ∙ cong (λ n → FS.repeat ℚAdd n one) bool-component-count-two
    ∙ repeat-one-twice

  bool-base-point-weight-one : (b : Bool)
    → point-weight2 bool-base b ≡ one
  bool-base-point-weight-one b =
    LC.groupoid-point-weight bool-groupoid b ∙ bool-point-weight-one b

  bool-base-component-weight-one : (c : ST.∥ Bool ∥₂)
    → component-weight2 bool-base c ≡ one
  bool-base-component-weight-one c =
    LC.groupoid-component-weight bool-groupoid c ∙ bool-component-weight-one c

  bool-base-cardinality-two : hcard2 bool-base ≡ two
  bool-base-cardinality-two =
    LC.hcard2-extends-hcard1 bool-groupoid ∙ bool-fiber-cardinality-two

  bool-base-is-disconnected : isContr ST.∥ Bool ∥₂ → ⊥
  bool-base-is-disconnected c = false≢true
    (cong (ST.rec isSetBool (λ b → b))
      (sym (snd c ST.∣ false ∣₂) ∙ snd c ST.∣ true ∣₂))

-- Arbitrary finite witnesses are parameters of these opaque helpers.
-- finiteSum-Bool is an existing, inspected snapshot theorem.  This is a
-- smaller alternative to rebuilding Bool ≃ Unit ⊎ Unit and coproduct sums.
-- invIso is intentional: its forward map is definitionally ST.∣_∣₂.
private
  bool-components-equiv : Bool ≃ ST.∥ Bool ∥₂
  bool-components-equiv =
    isoToEquiv (invIso (ST.setTruncIdempotentIso isSetBool))

abstract
  qsum-Bool-evaluation : (p : isFinSet Bool) (f : Bool → ℚ)
    → qsum (Bool , p) f ≡ Rat._+_ (f false) (f true)
  qsum-Bool-evaluation p f = qsum-β (Bool , p) f
    ∙ finiteSum-Bool ℚAdd p f

  sumFinite-Bool-components : (p : isFinSet ST.∥ Bool ∥₂)
    (f : ST.∥ Bool ∥₂ → ℚ)
    → sumFinite p f ≡ Rat._+_ (f ST.∣ false ∣₂) (f ST.∣ true ∣₂)
  sumFinite-Bool-components p f =
    sym (qsum-β (ST.∥ Bool ∥₂ , p) f)
    ∙ qsum-equiv bool-components-equiv isFinSetBool p f
    ∙ qsum-Bool-evaluation isFinSetBool (λ b → f ST.∣ b ∣₂)

heterogeneous-fibers : Bool → Type₀
heterogeneous-fibers false = Unit
heterogeneous-fibers true = Bool

heterogeneous-finite : (b : Bool) → PiFiniteGroupoid (heterogeneous-fibers b)
heterogeneous-finite false = unit-groupoid
heterogeneous-finite true = bool-groupoid

HeterogeneousTotal : Type₀
HeterogeneousTotal = Σ Bool heterogeneous-fibers

-- Exact alias of the new interface's representative-free weighted sum.
-- It does not redefine hcard/hcard2 or add a numerical premise.
representativefreeRHS : ℚ
representativefreeRHS = D.disconnected-rhs
  bool-base heterogeneous-fibers heterogeneous-finite

abstract
  heterogeneous-summand-at : (b : Bool)
    → D.weighted-summand bool-base heterogeneous-fibers heterogeneous-finite
        ST.∣ b ∣₂ ≡ hcard (heterogeneous-finite b)
  heterogeneous-summand-at b = cong₂ Rat._·_
      (D.fiber-cardinality-β bool-base heterogeneous-fibers heterogeneous-finite b)
      (component-weight2-β bool-base b ∙ bool-base-point-weight-one b)
    ∙ Rat.·IdR (hcard (heterogeneous-finite b))

  heterogeneous-rhs-symbolic : representativefreeRHS
    ≡ Rat._+_ (hcard unit-groupoid) (hcard bool-groupoid)
  heterogeneous-rhs-symbolic = sumFinite-Bool-components
      (PiFinite2.finite-components bool-base)
      (D.weighted-summand bool-base heterogeneous-fibers heterogeneous-finite)
    ∙ cong₂ Rat._+_
        (heterogeneous-summand-at false) (heterogeneous-summand-at true)

  heterogeneous-rhs-three : representativefreeRHS ≡ three
  heterogeneous-rhs-three = heterogeneous-rhs-symbolic
    ∙ cong₂ Rat._+_ unit-fiber-cardinality-one bool-fiber-cardinality-two
    ∙ one-plus-two-is-three

  -- This tests the ACTUAL general theorem, with any supplied total witness.
  -- No connectedness hypothesis or selected basepoint appears in its type.
  heterogeneous-total-formula-for : (total-fin : PiFinite2 HeterogeneousTotal)
    → hcard2 total-fin ≡ representativefreeRHS
  heterogeneous-total-formula-for total-fin =
    D2.disconnected-fibration-formula bool-base
      heterogeneous-fibers heterogeneous-finite total-fin

  heterogeneous-total-mass-symbolic-for : (total-fin : PiFinite2 HeterogeneousTotal)
    → hcard2 total-fin ≡ Rat._+_ (hcard unit-groupoid) (hcard bool-groupoid)
  heterogeneous-total-mass-symbolic-for total-fin =
    heterogeneous-total-formula-for total-fin ∙ heterogeneous-rhs-symbolic

  heterogeneous-total-mass-three-for : (total-fin : PiFinite2 HeterogeneousTotal)
    → hcard2 total-fin ≡ three
  heterogeneous-total-mass-three-for total-fin =
    heterogeneous-total-formula-for total-fin ∙ heterogeneous-rhs-three

  -- Separate smoke test of the theorem packet, including its finiteness fst.
  heterogeneous-theorem : D.DisconnectedConclusion
    bool-base heterogeneous-fibers heterogeneous-finite
  heterogeneous-theorem = D2.disconnected-fibration-theorem
    bool-base heterogeneous-fibers heterogeneous-finite

  heterogeneous-total-finite : PiFinite2 HeterogeneousTotal
  heterogeneous-total-finite = fst heterogeneous-theorem

  heterogeneous-total-mass-three : hcard2 heterogeneous-total-finite ≡ three
  heterogeneous-total-mass-three = snd heterogeneous-theorem ∙ heterogeneous-rhs-three

-- Empty base: FinSet's library Fin 0 is definitionally Empty.  Thus the exact
-- library helper is isFinSetFin {n = 0}, not an invented isFinSetEmpty name.
empty-groupoid : PiFiniteGroupoid ⊥
PiFiniteGroupoid.groupoid empty-groupoid =
  isSet→isGroupoid (isProp→isSet isProp⊥)
PiFiniteGroupoid.finite-components empty-groupoid = EquivPresIsFinSet
  (invEquiv (ST.setTruncIdempotent≃ (isProp→isSet isProp⊥)))
  (isFinSetFin {n = 0})
PiFiniteGroupoid.finite-loops empty-groupoid ()

empty-base : PiFinite2 ⊥
empty-base = LC.groupoid-as-two-finite empty-groupoid

empty-fibers : ⊥ → Type₀
empty-fibers _ = Unit

empty-finite : (b : ⊥) → PiFiniteGroupoid (empty-fibers b)
empty-finite ()

EmptyTotal : Type₀
EmptyTotal = Σ ⊥ empty-fibers

empty-representativefreeRHS : ℚ
empty-representativefreeRHS =
  D.disconnected-rhs empty-base empty-fibers empty-finite

private
  empty-components-elim : ST.∥ ⊥ ∥₂ → ⊥
  empty-components-elim = ST.rec (isProp→isSet isProp⊥) (λ x → x)

abstract
  empty-rhs-zero : empty-representativefreeRHS ≡ zeroQ
  empty-rhs-zero = finiteSum-empty ℚAdd
    (PiFinite2.finite-components empty-base) empty-components-elim
    (D.weighted-summand empty-base empty-fibers empty-finite)

  empty-total-formula-for : (total-fin : PiFinite2 EmptyTotal)
    → hcard2 total-fin ≡ empty-representativefreeRHS
  empty-total-formula-for total-fin = D2.disconnected-fibration-formula
    empty-base empty-fibers empty-finite total-fin

  empty-total-mass-zero-for : (total-fin : PiFinite2 EmptyTotal)
    → hcard2 total-fin ≡ zeroQ
  empty-total-mass-zero-for total-fin = empty-total-formula-for total-fin ∙ empty-rhs-zero

  -- There is no basepoint argument, even for obtaining the total witness.
  empty-theorem : D.DisconnectedConclusion empty-base empty-fibers empty-finite
  empty-theorem = D2.disconnected-fibration-theorem empty-base empty-fibers empty-finite

  empty-total-finite : PiFinite2 EmptyTotal
  empty-total-finite = fst empty-theorem

  empty-total-mass-zero : hcard2 empty-total-finite ≡ zeroQ
  empty-total-mass-zero = snd empty-theorem ∙ empty-rhs-zero
